{
  description = "Izom native anti-unification and trace recovery";
  inputs.ifrl.url = "github:heartpunk/ifrl/e976728d8d315092bd9ada34cb7f0c70639ba284";
  inputs.nixpkgs.follows = "ifrl/nixpkgs";

  outputs = { nixpkgs, ... }:
    let
      systems = [ "aarch64-darwin" "x86_64-darwin" "aarch64-linux" "x86_64-linux" ];
    in {
      devShells = nixpkgs.lib.genAttrs systems (system:
        let pkgs = nixpkgs.legacyPackages.${system};
        in {
          # Elan reads Izom's lean-toolchain. IFRL's default shell has its own Lean.
          default = pkgs.mkShellNoCC { packages = [ pkgs.elan ]; };
        });
    };
}
