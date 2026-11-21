/*
  Local derivations for the gate tools whose version must match the
  Dockerfile gate image (.exophial/gate/Dockerfile), per D9
  (docs/plans/nix-images.md in exophial): a version pin is a local
  definition used by the one image that needs it, never a
  nixpkgs-wide overlay.
*/
{ pkgs }:
{
  # The upstream static musl release, the exact version the Dockerfile
  # image pins (ghcr.io/astral-sh/uv:0.11.2-python3.12-trixie-slim).
  uv = pkgs.stdenvNoCC.mkDerivation {
    pname = "uv";
    version = "0.11.2";
    src = pkgs.fetchurl {
      url = "https://github.com/astral-sh/uv/releases/download/0.11.2/uv-x86_64-unknown-linux-musl.tar.gz";
      hash = "sha256-RwDZ/HVzQkdYfes+Jd0sbCT0rGno/pHWrK1KYBMRXAY=";
    };
    installPhase = ''
      runHook preInstall
      install -Dm755 uv $out/bin/uv
      install -Dm755 uvx $out/bin/uvx
      runHook postInstall
    '';
    meta.mainProgram = "uv";
  };
}
