{
  description = "Izom native anti-unification and trace recovery";
  inputs.ifrl.url = "git+ssh://git@github.com/heartpunk/ifrl.git?ref=ci/wave-1&rev=5cca8cb3235ebe8288e43a254d05380b10189f37&allRefs=1";
  inputs.nixpkgs.follows = "ifrl/nixpkgs";
  outputs = { nixpkgs, ifrl, ... }:
    let systems = [ "aarch64-darwin" "x86_64-darwin" "aarch64-linux" "x86_64-linux" ];
    in { devShells = nixpkgs.lib.genAttrs systems (system:
      let pkgs = import nixpkgs { inherit system; };
      in { default = pkgs.mkShell { inputsFrom = [ ifrl.devShells.${system}.default ]; packages = [ pkgs.elan ]; }; }); };
}
