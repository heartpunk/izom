{
  description = "Izom native anti-unification and trace recovery";
  inputs.ifrl.url = "git+ssh://git@github.com/heartpunk/ifrl.git?rev=812c5201e78febb0d863a2af5b27dc0a2fbd085a";
  inputs.nixpkgs.follows = "ifrl/nixpkgs";
  outputs = { nixpkgs, ifrl, ... }:
    let systems = [ "aarch64-darwin" "x86_64-darwin" "aarch64-linux" "x86_64-linux" ];
    in { devShells = nixpkgs.lib.genAttrs systems (system:
      let pkgs = import nixpkgs { inherit system; };
      in { default = pkgs.mkShell { inputsFrom = [ ifrl.devShells.${system}.default ]; packages = [ pkgs.elan ]; }; }); };
}
