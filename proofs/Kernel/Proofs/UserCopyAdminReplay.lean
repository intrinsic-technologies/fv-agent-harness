import Kernel.Proofs.UserCopyAdminTrack
import Kernel.Proofs.UserCopyReplay

namespace Kernel.Proofs.CopyReplay
open Lean Elab Command
open Kernel.Proofs.Direct.SlotModel.HighCert
set_option autoImplicit false
set_option maxRecDepth 8192

private def adminRules : NameMap Name :=
  let rules : List (Name × Name) :=
    [(``DTrackL, ``AdminTrack), (``DTrackL.done, ``AdminTrack.done),
     (``DTrackL.bind, ``AdminTrack.bind), (``DTrackL.issue, ``AdminTrack.issue),
     (``DTrackL.dma, ``AdminTrack.dma), (``DTrackL.jcc, ``AdminTrack.jcc),
     (``DTrackL.follow, ``AdminTrack.follow), (``TickD, ``AdminTrackTick)]
  rules.foldl (fun table rule => table.insert rule.1 rule.2) {}

private partial def checkSites (e : Expr) : Expr :=
  e.replace fun t =>
    if t.isAppOfArity ``DTrackL.issue 17 || t.isAppOfArity ``DTrackL.dma 18 ||
        t.isAppOfArity ``DTrackL.jcc 20 then
      let ok := mkApp2 (mkConst ``Eq.refl [.succ .zero]) (mkConst ``Bool) (mkConst ``Bool.false)
      some (mkApp (mkAppN t.getAppFn (t.getAppArgs.map checkSites)) ok)
    else none

elab "recheck_admin_aq " track:ident tick:ident " in " roots:ident+ : command => do
  let s : Substitution := ⟨`Kernel.Proofs.CopyAdmin, adminRules⟩
  liftCoreM do
    run s #[``DTrackL.weaken, ``DTrackL.iterate, ``DTrackL.atPc, track.getId, tick.getId]
    for root in roots do
      let env ← getEnv
      let n := root.getId
      let some (.thmInfo d) := env.find? n | throwError "Expected an AQ theorem at {n}"
      let name := s.dest ++ n
      let type := s.apply env d.type
      let value := s.apply env (checkSites d.value)
      try
        addDecl (.thmDecl { name, levelParams := d.levelParams, type, value })
      catch ex =>
        throwError "AQ instruction recheck failed at {n}\n{ex.toMessageData}"

end Kernel.Proofs.CopyReplay
