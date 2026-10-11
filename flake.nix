{
  description = "Izom native anti-unification and trace recovery";
  inputs.ifrl.url = "git+ssh://git@github.com/heartpunk/ifrl.git?rev=46c35e52726d1f595d9d25e453062f5af1905db9";
  inputs.nixpkgs.follows = "ifrl/nixpkgs";
  outputs = { nixpkgs, ifrl, ... }:
    let systems = [ "aarch64-darwin" "x86_64-darwin" "aarch64-linux" "x86_64-linux" ];
    in { devShells = nixpkgs.lib.genAttrs systems (system:
      let pkgs = import nixpkgs { inherit system; };
      in { default = pkgs.mkShell { inputsFrom = [ ifrl.devShells.${system}.default ]; packages = [ pkgs.elan ]; }; }); };
}
