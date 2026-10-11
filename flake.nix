{
  description = "Izom native anti-unification and trace recovery";
  inputs.ifrl.url = "git+ssh://git@github.com/heartpunk/ifrl.git?rev=04f9fb38cf205ab091cb690b6b58f711b65edf54";
  inputs.nixpkgs.follows = "ifrl/nixpkgs";
  outputs = { nixpkgs, ifrl, ... }:
    let systems = [ "aarch64-darwin" "x86_64-darwin" "aarch64-linux" "x86_64-linux" ];
    in { devShells = nixpkgs.lib.genAttrs systems (system:
      let pkgs = import nixpkgs { inherit system; };
      in { default = pkgs.mkShell { inputsFrom = [ ifrl.devShells.${system}.default ]; packages = [ pkgs.elan ]; }; }); };
}
