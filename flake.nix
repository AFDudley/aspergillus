{
  description = "aspergillus: the commit-boundary gate image, built with Nix (nix-images migration, Milestone 3)";

  # D-pin: nixos-25.05, the same channel the gate-image migration pinned
  # elsewhere.
  inputs = {
    # Pinned to the exact revision exophial's own flake.lock resolves
    # (not merely the nixos-25.05 branch head): four repos build gate
    # images from the same host Nix store, and a shared revision is
    # what makes their toolchain derivations content-address to the
    # same store paths instead of each building its own copy.
    nixpkgs.url = "github:NixOS/nixpkgs/ac62194c3917d5f474c1a844b6fd6da2db95077d";

    pyproject-nix = {
      url = "github:pyproject-nix/pyproject.nix";
      inputs.nixpkgs.follows = "nixpkgs";
    };

    uv2nix = {
      url = "github:pyproject-nix/uv2nix";
      inputs.pyproject-nix.follows = "pyproject-nix";
      inputs.nixpkgs.follows = "nixpkgs";
    };

    pyproject-build-systems = {
      url = "github:pyproject-nix/build-system-pkgs";
      inputs.pyproject-nix.follows = "pyproject-nix";
      inputs.uv2nix.follows = "uv2nix";
      inputs.nixpkgs.follows = "nixpkgs";
    };

    # Its own nixpkgs pin, not `follows`: its patched skopeo needs a
    # newer skopeo vendor tree than nixos-25.05's 1.18.0. It builds only
    # the nix2container tool and that skopeo, never the image's
    # contents.
    nix2container.url = "github:nlewo/nix2container";
  };

  outputs =
    {
      nixpkgs,
      pyproject-nix,
      uv2nix,
      pyproject-build-systems,
      nix2container,
      ...
    }:
    let
      inherit (nixpkgs) lib;
      system = "x86_64-linux";
      pkgs = nixpkgs.legacyPackages.${system};
      pins = import ./nix/pins.nix { inherit pkgs; };
      n2c = nix2container.packages.${system}.nix2container;

      # python/: the uv project root (python/pyproject.toml,
      # python/uv.lock), per D5.
      workspace = uv2nix.lib.workspace.loadWorkspace { workspaceRoot = ./python; };

      overlay = workspace.mkPyprojectOverlay {
        sourcePreference = "wheel";
      };

      # hatchling's `build_editable` imports `editables`, which
      # aspergillus's own `[build-system] requires` does not list (the
      # same uv2nix gotcha exophial's own flake.nix documents). The
      # hatchling chain itself (pathspec, pluggy, packaging,
      # trove-classifiers) is the uv2nix docs' worked example, kept here
      # so a source build of hatchling never trips the same gap.
      buildSystemOverrides = final: prev: {
        aspergillus = prev.aspergillus.overrideAttrs (old: {
          nativeBuildInputs =
            (old.nativeBuildInputs or [ ])
            ++ final.resolveBuildSystem {
              hatchling = [ ];
              editables = [ ];
            };
        });
        hatchling = prev.hatchling.overrideAttrs (old: {
          nativeBuildInputs =
            (old.nativeBuildInputs or [ ])
            ++ final.resolveBuildSystem {
              pathspec = [ ];
              pluggy = [ ];
              packaging = [ ];
              trove-classifiers = [ ];
            };
        });
        pathspec = prev.pathspec.overrideAttrs (old: {
          nativeBuildInputs = (old.nativeBuildInputs or [ ]) ++ final.resolveBuildSystem { flit-core = [ ]; };
        });
        pluggy = prev.pluggy.overrideAttrs (old: {
          nativeBuildInputs = (old.nativeBuildInputs or [ ]) ++ final.resolveBuildSystem { setuptools = [ ]; };
        });
        packaging = prev.packaging.overrideAttrs (old: {
          nativeBuildInputs = (old.nativeBuildInputs or [ ]) ++ final.resolveBuildSystem { flit-core = [ ]; };
        });
        trove-classifiers = prev.trove-classifiers.overrideAttrs (old: {
          nativeBuildInputs = (old.nativeBuildInputs or [ ]) ++ final.resolveBuildSystem { setuptools = [ ]; };
        });
      };

      python = pkgs.python312;

      pythonSet =
        (pkgs.callPackage pyproject-nix.build.packages { inherit python; }).overrideScope
          (
            lib.composeManyExtensions [
              pyproject-build-systems.overlays.default
              overlay
              buildSystemOverrides
            ]
          );

      # The commit-boundary gate image (D4: the fixed attribute name
      # every repository's flake exposes).
      aspergillusGate = import ./nix/gate.nix {
        inherit
          pkgs
          n2c
          pythonSet
          workspace
          pins
          ;
      };
    in
    {
      packages.${system} = {
        exophial-gate = aspergillusGate;
      };
    };
}
