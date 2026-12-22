import Kernel.Proofs.FamilyExecCommitVectorCall
import Kernel.Proofs.RunServiceCounters
import Kernel.Proofs.EgressRunPassive

namespace Kernel.Proofs.Direct.SlotModel.ProcessRun.Family
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Direct.LoaderBoundary (AvoidCert)
open Kernel.Proofs.Registry.PC
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000
set_option pp.structureInstances false

namespace VectorQueue

def Words (p : Addr) : Prop :=
  Window 0x62a9c0 22 p ∨ RunService.CounterBytes p ∨ EgressRun.TxIndices p

def Keep (p : Addr) : Prop := ExecStackLocal p ∨ Words p

variable {p : Addr} {m u : Ram}

theorem cellStore (h : ExecVectorCell p) (v : Addr) (fr : Frame Keep m u) :
    Frame Keep m (memStore u p v) := by
  obtain ⟨lo,hi⟩ := h
  refine Frame.afterWrite _ _ _ fr (by omega) ?_
  rintro q (old | extra) a b
  · exact execVectorOutside old (by omega) (by omega)
  unfold Words RunService.CounterBytes EgressRun.TxIndices Window at extra
  omega

theorem stackStore (v : Addr) (atSlot : p = 0x123fe48 ∨ p = 0x123fe60) :
    Frame Keep m (memStore m p v) := by
  have pos : p.toNat = 0x123fe48 ∨ p.toNat = 0x123fe60 := by
    rcases atSlot with rfl | rfl <;> decide
  have extra : Frame Words m (memStore m p v) := by
    refine Frame.afterWrite _ _ _ (.refl _) (by omega) ?_
    intro q h a b
    unfold Words RunService.CounterBytes EgressRun.TxIndices Window at h
    omega
  rintro q (old | word)
  · exact execStackWrite v atSlot q old
  · exact extra q word

structure ExecCounts (i : Fin 16) (ptr : Addr) (m : Ram) (argc total : Nat) (x : View) : Prop
    extends ExecVecRegs i ptr x where
  frame : Frame Keep m x.ram
  count : x.regs[0] = bump argc
  sumEq : x.regs[2] = bump total

structure ExecArgLoop (i : Fin 16) (ptr : Addr) (m : Ram) (argc total k : Nat) (x : View) : Prop
    extends ExecCounts i ptr m argc total x where
  pc : x.pc = if k = argc then 0x2018ca else 0x2018b0
  cursor : x.regs[6] = bump (8*k)
  size : x.regs[1] = bump (8*argc)

structure ExecArgEnd (i : Fin 16) (ptr : Addr) (m : Ram) (argc total : Nat) (x : View) : Prop
    extends ExecCounts i ptr m argc total x where
  pc : x.pc = 0x2018d4
  term : x.regs[1] = bump (argc+1)

structure ExecEnvRegs (i : Fin 16) (ptr : Addr) (m : Ram) (total k : Nat) (x : View) : Prop
    extends ExecCounts i ptr m k total x where
  term : x.regs[1] = bump (k+1)

structure ExecEnvLoop (i : Fin 16) (ptr : Addr) (m : Ram) (total k : Nat) (x : View) : Prop
    extends ExecEnvRegs i ptr m total k x where
  pc : x.pc = if k = total then 0x20190d else 0x2018f0

structure ExecVectorEnd (i : Fin 16) (ptr : Addr) (m : Ram) (total : Nat) (x : View) : Prop
    extends ExecVecRegs i ptr x where
  pc : x.pc = 0x20193f
  words : x.regs[1] = bump (total+5)
  frame : Frame Keep m x.ram

structure ExecVectorCall (i : Fin 16) (ptr : Addr) (m : Ram) (total : Nat) (x : View) : Prop where
  call : ExecStackCopy i (execVectorAddr ptr total) 0x211c20 (execVectorBytes total) 0x20195e x
  saved : memLoad x.ram 0x123fe60 64 = execVectorAddr ptr total
  frame : Frame Keep m x.ram

open Lean Elab Command in
run_cmd do
  let src := `Kernel.Proofs.Direct.SlotModel.ProcessRun.Family
  let dst ← getCurrNamespace
  for key in [`execVectorCount, `execArgStart, `execArgStep, `execArgFinish, `execArgEmpty,
      `execArgs, `execArgTerm, `execEnvStart, `execEnvStep, `execEnv, `execVectorNulls,
      `execVectorEnd, `execVectorPush, `execVectorCall] do
    let env ← getEnv
    let some (.thmInfo th) := env.find? (src ++ key) | throwError "Missing vector proof {key}"
    let rename := fun (n : Name) =>
      if n == src ++ `ExecStackLocal then dst ++ `Keep
      else if n == src ++ `ExecVectorCell.store then dst ++ `cellStore
      else if n == src ++ `execStackWrite then dst ++ `stackStore
      else
        let toName := n.replacePrefix src dst
        if env.contains toName then toName else n
    let widen := fun (e : Expr) =>
      let changed := e.replace fun t => match t with
        | .const n us => if rename n != n then some (.const (rename n) us) else none
        | _ => none
      changed.replace fun t => match t with
        | .proj n idx x => if rename n != n then some (.proj (rename n) idx x) else none
        | _ => none
    let type := widen th.type
    if type == th.type then throwError "Unchanged vector certificate {key}"
    liftCoreM (addDecl (.thmDecl {
      name := dst ++ key
      type := type
      value := widen th.value
      levelParams := th.levelParams }))

end VectorQueue

theorem execVectorCallP {x : View} {i : Fin 16} {ptr : Addr} {argc envc : Nat}
    (pc : x.pc = 0x201881) (regs : ExecVecRegs i ptr x)
    (a : memLoad x.ram 0x210b10 32 = BitVec.ofNat 32 argc)
    (e : memLoad x.ram 0x210b14 32 = BitVec.ofNat 32 envc) (bound : argc + envc ≤ 32) :
    PhysicalJournal.Cert (execVectorCost argc envc + 8) x (fun z =>
      ExecVectorCall i ptr x.ram (argc+envc) z ∧
      Frame (fun p => Window 0x62a9c0 22 p ∨ RunService.CounterBytes p ∨ EgressRun.TxIndices p)
        x.ram z.ram) := by
  apply AvoidCert.weaken (VectorQueue.execVectorCall pc regs a e bound)
  intro z h
  exact ⟨⟨h.call,h.saved,h.frame.mono fun _ hp => .inl hp⟩,h.frame.mono fun _ hp => .inr hp⟩

end Kernel.Proofs.Direct.SlotModel.ProcessRun.Family
