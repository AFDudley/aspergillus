/*
  The commit-boundary gate image, built with Nix2container layers
  (docs/plans/nix-images.md, decisions D3/D4/D9/D11).

  The gate command is `uv run --directory python pytest tests -q`
  (.exophial/config.yaml). The image needs only: uv (pinned to the
  Dockerfile's own version, nix/pins.nix), the locked Python venv for
  python/, and bun (repo_parameters.json's `environment_command`).

  Layout, mirroring the exophial repository's own nix/gate.nix:

    toolsLayer   bash, coreutils, git, bun, the pinned uv
    depsLayer    the locked Python dependency venv (keyed on
                 python/uv.lock)
    per commit   the judged tree, with the venv rooted at
                 /gate/python/.venv (editable aspergillus included)

  The image sets no ENTRYPOINT, the same contract the Dockerfile gate
  image already satisfies (its own Dockerfile declares none): the
  gate command's own argv runs directly as the container's process.
*/
{
  pkgs,
  n2c,
  pythonSet,
  workspace,
  pins,
}:
let
  # exophial and aspergillus (this package) editable, rooted at
  # /gate/python -- the uv project root (python/pyproject.toml).
  editableSet = pythonSet.overrideScope (
    workspace.mkEditablePyprojectOverlay { root = "/gate/python"; }
  );
  gateVenv = editableSet.mkVirtualEnv "aspergillus-gate-env" workspace.deps.groups;

  # The judged tree at /gate, with `.venv` linked at /gate/python/.venv
  # so `uv run --directory python` finds it at its default path.
  gateTree = pkgs.runCommand "aspergillus-gate-tree" { } ''
    mkdir -p $out/gate
    cp -r ${../.}/. $out/gate/
    chmod -R u+w $out/gate
    ln -s ${gateVenv} $out/gate/python/.venv
  '';

  toolPaths = [
    (pkgs.dockerTools.fakeNss.override { extraGroupLines = [ "nogroup:x:65534:" ]; })
    pkgs.bashInteractive
    pkgs.coreutils
    pkgs.gnugrep
    pkgs.gnused
    pkgs.findutils
    pkgs.gnutar
    pkgs.gzip
    pkgs.which
    pkgs.git
    pkgs.cacert
    pkgs.bun
    pins.uv
  ];

  toolsEnv = pkgs.buildEnv {
    name = "aspergillus-gate-tools";
    paths = toolPaths;
    ignoreCollisions = true;
  };

  toolsLayer = n2c.buildLayer {
    copyToRoot = [ toolsEnv ];
  };
  depsLayer = n2c.buildLayer {
    deps = [ gateVenv ];
    layers = [ toolsLayer ];
  };
in
n2c.buildImage {
  name = "localhost/aspergillus-gate";
  layers = [
    toolsLayer
    depsLayer
  ];
  copyToRoot = [ gateTree ];
  config = {
    WorkingDir = "/gate";
    Env = [
      "PATH=/gate/python/.venv/bin:/bin"
      "HOME=/root"
      "SSL_CERT_FILE=${pkgs.cacert}/etc/ssl/certs/ca-bundle.crt"
      # uv2nix's guidance for a Nix-built venv with `uv run`: never
      # sync, never download a Python.
      "UV_NO_SYNC=1"
      "UV_PYTHON_DOWNLOADS=never"
    ];
  };
}
