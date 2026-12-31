{
  description = "Izom native anti-unification and trace recovery";
  inputs.ifrl.url = "github:heartpunk/ifrl/5f67049576962b25e664515a1b1db4b8dc6eeb24";
  inputs.nixpkgs.follows = "ifrl/nixpkgs";

  outputs = { nixpkgs, ifrl, ... }:
    let
      systems = [ "aarch64-darwin" "x86_64-darwin" "aarch64-linux" "x86_64-linux" ];
    in {
      devShells = nixpkgs.lib.genAttrs systems (system:
        let pkgs = nixpkgs.legacyPackages.${system};
        in {
          # Pin IZOM's own 4.34 binary independently of IFRL's 4.36 worker.
          ci = let
            tools = import nixpkgs {
              inherit system;
              overlays = [ (ifrl.lib.lean4-nix.readToolchainFile {
                toolchain = ./lean-toolchain;
                binary = true;
              }) ];
            };
            bazel = import "${ifrl}/nix/bazel.nix" { pkgs = tools; };
          in tools.mkShellNoCC {
            packages = [ bazel tools.lean tools.git tools.python312 ];
            IFRL_SRC = ifrl.outPath;
            IZOM_LEAN = "${tools.lean}/bin/lean";
          };
          # Elan reads Izom's lean-toolchain. IFRL's default shell has its own Lean.
          default = pkgs.mkShellNoCC { packages = [ pkgs.elan ]; };
        });
    };
}
