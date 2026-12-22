import Kernel.Proofs.UserFaultLeafTrap
import Kernel.Proofs.UserCopyReplay
import Kernel.Proofs.PrepMapSeekChoice

namespace Kernel.Proofs.Direct.ProcessOutside.Fault
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform
open Direct.LoaderBoundary (Avoids)
open SlotModel.SysSeek (ReadByte)
open Registry.PC.FaultLeaf (Far)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 450000

def Extra (p : Addr) : Prop := NetRun.DenialVisit.PassiveBytes p ∨ ReadByte p

def Keep (p : Addr) : Prop := SlotModel.SysTransition.History.Protected p ∨ Extra p

theorem old {p : Addr} (h : Registry.PC.FaultLeaf.Keep p) : Keep p :=
  h.elim Or.inl (fun hp => .inr (.inl hp))

theorem keepInput (p : Addr) (h : Keep p) : Inputs p := by
  rcases h with hist | passive | file
  · exact Registry.PC.FaultLeaf.keepInput p (.inl hist)
  · exact Registry.PC.FaultLeaf.keepInput p (.inr passive)
  exact ReadByte.input file

theorem miss {a : Addr} {n : Nat} {v : BitVec n} {P : Addr → Prop}
    (ok : Avoids P (Write.store a v).journal) (hi : a.toNat + n/8 ≤ 2^64)
    (lo : 0x629300 ≤ a.toNat) :
    Avoids ReadByte (Write.store a v).journal := by
  refine .store ok.1 ?_ hi
  intro p hp here
  unfold Window at hp
  rcases here with tab | file
  · have := tab.records
    unfold FsRun.Records at this
    omega
  omega

theorem storeW {a : Addr} {n : Nat} {v : BitVec n}
    (mac : Separate a (n/8) 0x62a9c6 6) (flag : Separate a (n/8) 0x62a9d8 4)
    (lo : 0x222ae0 ≤ a.toNat) (hi : a.toNat + n/8 ≤ 0x1a00000)
    (far : decide (Far a.toNat (n/8)) = true) (high : decide (0x629300 ≤ a.toNat) = true) :
    Avoids Keep (Write.store a v).journal := by
  have ok := Registry.PC.FaultLeaf.storeW (v := v) mac flag lo hi far
  have files := miss ok mac.1 (of_decide_eq_true high)
  refine ⟨ok.1,?_⟩
  rintro p b mem (hist | passive | file)
  · exact ok.2 p b mem (.inl hist)
  · exact ok.2 p b mem (.inr passive)
  exact files.2 p b mem file

theorem stack {a : Addr} {n : Nat} {v : BitVec n}
    (mac : Separate a (n/8) 0x62a9c6 6) (flag : Separate a (n/8) 0x62a9d8 4)
    (lo : 0x1220000 ≤ a.toNat) (hi : a.toNat + n/8 ≤ 0x1240000) :
    Avoids (fun p => Keep p ∨ SlotModel.Trap.Ist p) (Write.store a v).journal := by
  have ok := Registry.PC.FaultLeaf.Dispatch.SlotModel.FaultDispatch.Journal.stack
    (v := v) mac flag lo hi
  have files := miss ok mac.1 (by omega)
  refine ⟨ok.1,?_⟩
  rintro p b mem ((hist | passive | file) | ist)
  · exact ok.2 p b mem (.inl (.inl hist))
  · exact ok.2 p b mem (.inl (.inr passive))
  · exact files.2 p b mem file
  exact ok.2 p b mem (.inr ist)

open Lean Elab Command

elab "outside_landing " ids:ident+ : command => do
  let sub : CopyReplay.Substitution := ⟨`Kernel.Proofs.OutsideTrap,
    ({} : NameMap Name).insert ``Registry.PC.FaultLeaf.Keep ``Keep⟩
  let yes := mkApp2 (mkConst ``Eq.refl [.succ .zero]) (mkConst ``Bool) (mkConst ``Bool.true)
  for id in ids do
    let src := `Kernel.Proofs.Registry.PC.FaultLeaf.Land.SlotModel.TrapLanding.Protection ++ id.getId
    let env ← getEnv
    let some (.thmInfo d) := env.find? src | throwError "Expected a landing certificate at {src}"
    let value := d.value.replace fun t =>
      if t.isAppOfArity ``Registry.PC.FaultLeaf.storeW 8 then
        some (mkApp (mkAppN (mkConst ``storeW) t.getAppArgs) yes)
      else none
    liftCoreM (addDecl (.thmDecl {
      name := sub.dest ++ src
      type := sub.apply env d.type
      value := sub.apply env value
      levelParams := d.levelParams }))

end Kernel.Proofs.Direct.ProcessOutside.Fault
