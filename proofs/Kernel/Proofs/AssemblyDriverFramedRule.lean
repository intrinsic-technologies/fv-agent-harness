import Kernel.Proofs.AssemblyDriverCheckedPlan
import Kernel.Proofs.AssemblyDriverCheckedEntry
import Kernel.Proofs.AssemblyPhysicalLeaf

namespace Kernel.Proofs.Direct.SlotModel.SysTransition.Driver.Framed
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Proofs.Direct.Schedule
open Direct.LoaderBoundary (AvoidCert Avoids)
open NetRun.DenialVisit (PassiveBytes)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 450000

def Words (p : Addr) : Prop :=
  Window 0x20d1f4 4 p ∨ NanoTime.Sys.clockBytes p ∨ NetRun.BudgetBytes p ∨
    Window 0x62a9e0 2 p ∨ RunService.CounterBytes p ∨ Window 0x62a9c0 22 p

theorem Words.bounds {p : Addr} (h : Words p) :
    (0x20d1f4 ≤ p.toNat ∧ p.toNat < 0x20d208) ∨
    (0x629968 ≤ p.toNat ∧ p.toNat < 0x629978) ∨
    (0x62a988 ≤ p.toNat ∧ p.toNat < 0x62a9f0) := by
  unfold Words NanoTime.Sys.clockBytes NetRun.BudgetBytes RunService.CounterBytes Window at h
  omega

theorem Words.input (p : Addr) (h : Words p) : Inputs p := by
  have := h.bounds
  exact SlotModel.Workspace.input (.inl ⟨by omega,by omega⟩)

theorem fromGuard {p : Addr} (h : PassiveBytes p) : GuardBytes p ∨ Words p := by
  rcases h with hp|pid|clock|budget|admin
  · exact .inl hp
  · exact .inr (.inl pid)
  · exact .inr (.inr (.inl clock))
  · exact .inr (.inr (.inr (.inl budget)))
  · exact .inr (.inr (.inr (.inr (.inl admin))))

def Protected (p : Addr) : Prop := Driver.Protected p ∨ Words p

theorem protect {a : Addr} {n : Nat} {v : BitVec n}
    (ok : Avoids Driver.Protected (Write.store a v).journal)
    (upper : a.toNat + n/8 ≤ 2^64)
    (apart : (0x20d208 ≤ a.toNat ∧ a.toNat + n/8 ≤ 0x629968) ∨
      (0x629978 ≤ a.toNat ∧ a.toNat + n/8 ≤ 0x62a988) ∨ 0x62aa00 ≤ a.toNat) :
    Avoids Protected (Write.store a v).journal := by
  refine ⟨ok.1,?_⟩
  rintro p b mem (old|fresh)
  · exact ok.2 p b mem old
  have bad := fresh.bounds
  obtain ⟨j,hj,rfl,_⟩ := (BusMemory.entry_iff a p v b).mp mem
  rw [addr_sum _ _ (by omega)] at bad
  omega

namespace LoaderBoundary

theorem protectedConst {a : Addr} {n : Nat} {v : BitVec n}
    (mac : Separate a (n/8) 0x62a9c6 6) (flag : Separate a (n/8) 0x62a9d8 4)
    (check : decide (0x222ae0 ≤ a.toNat ∧ a.toNat + n/8 ≤ 0x1a00000) = true)
    (bound : decide (a.toNat + n/8 ≤ 0x1604000 ∧
      (a.toNat + n/8 ≤ 0x62a988 ∨ 0x62aa00 ≤ a.toNat)) = true)
    (clock : decide (a.toNat + n/8 ≤ 0x629968 ∨ 0x629978 ≤ a.toNat) = true) :
    Avoids Protected (Write.store a v).journal := by
  have := of_decide_eq_true check
  have := of_decide_eq_true bound
  have := of_decide_eq_true clock
  exact protect (Driver.LoaderBoundary.protectedConst mac flag check bound) (by omega) (by omega)

theorem protectedSavedRsp (v : Addr) : Avoids Protected (Write.store 0x62a980 v).journal :=
  protect (Driver.LoaderBoundary.protectedSavedRsp v) (by decide) (by decide)

theorem protectedFrameWord {k : Nat} (i : Fin 16) (hk : k < 22) (v : Addr) :
    Avoids Protected (Write.store (cell (procTF i) k) v).journal := by
  have base := procTF_nat i
  have low : (cell (procTF i) k).toNat = (procTF i).toNat + 8*k :=
    addr_sum _ _ (by omega)
  exact protect (Driver.LoaderBoundary.protectedFrameWord i hk v) (by omega) (by omega)
end LoaderBoundary

namespace Safe
abbrev Proof := AvoidCert Protected NetRun.Pid.Checked

def Route (src dst nr : Addr) (cost : Nat) : Prop :=
  ∀ ⦃x : View⦄, x.pc = src → x.regs[8] = nr →
    Proof cost x (fun y => y.pc = dst ∧ y.regs = x.regs ∧ y.ram = x.ram)

def TailCall (pc dst : Addr) : Prop :=
  ∀ ⦃x : View⦄, x.pc = pc → Inside Inputs x.sp 8 →
    Proof 2 x (fun y => y.pc = dst ∧ y.regs = popped x ∧ y.ram = x.ram ∧ y.flags = x.flags)

theorem pushLog {i : Fin 16} {x : View} {ret : Addr} (h : Caller i ret x) (v : Addr) :
    Avoids Protected (Write.store (x.regs[4]-8) v).journal := by
  have lo := h.lo
  have hi := h.hi
  exact protect (Driver.Safe.pushLog h v) (by rw [h.sp]; omega) (.inr (.inr (by rw [h.sp]; omega)))
end Safe

open Lean Elab Command

private def original := `Kernel.Proofs.Direct.SlotModel.SysTransition.Driver.Checked
private def driver := `Kernel.Proofs.Direct.SlotModel.SysTransition.Driver
private def target := `Kernel.Proofs.Direct.SlotModel.SysTransition.Driver.Framed

private def replay (env : Environment) (owner out : Name) (e : Expr) : Expr :=
  let stores := e.replace fun t =>
    if t.isAppOfArity ``Driver.LoaderBoundary.protectedConst 7 then
      let yes := mkApp2 (mkConst ``Eq.refl [.succ .zero]) (mkConst ``Bool) (mkConst ``Bool.true)
      some (mkApp (mkAppN (mkConst ``LoaderBoundary.protectedConst) t.getAppArgs) yes)
    else none
  stores.replace fun t =>
    match t with
    | .const n us =>
      if owner.isPrefixOf n && env.contains (n.replacePrefix owner out) then
        some (.const (n.replacePrefix owner out) us)
      else if driver.isPrefixOf n then
        let dst := n.replacePrefix (if original.isPrefixOf n then original else driver) target
        if env.contains dst then some (.const dst us) else none
      else none
    | _ => none

private def replayAt (owner out id : Name) : CommandElabM Unit := do
  let env ← getEnv
  let src := owner ++ id
  let name := out ++ id
  let some (.thmInfo d) := env.find? src | throwError "Expected a theorem at {src}"
  let type := replay env owner out d.type
  let value := replay env owner out d.value
  liftCoreM (addDecl (.thmDecl { name, type, value, levelParams := d.levelParams }))

elab "slot_driver_framed " id:ident : command =>
  replayAt original target id.getId

elab "slot_driver_framed_in " src:ident dst:ident id:ident : command =>
  replayAt src.getId dst.getId id.getId

end Kernel.Proofs.Direct.SlotModel.SysTransition.Driver.Framed
