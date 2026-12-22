import Kernel.Proofs.NicBarAckGuard
import Kernel.Proofs.ColdGuardPagingNicPC
import Kernel.Proofs.NicBarGroupInspect

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.NicBar.Ack
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Proofs.Checked.Ena
open Kernel.Spec.World Kernel.Spec.Platform Kernel.Spec.Execution Kernel.Spec.Guarantees
open Kernel.Spec.Statement Kernel.Proofs.Registry
open EntryRestore.Nic.Link (Output)
open EntryRestore.Handoff (StringStep)
open LoaderBoundary.Direction (Guard)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {p exit pc : Addr} {old head : Fin 32} {dst : BitVec 3} {h q n i j : Nat}
  {x y : PlatformState} {r : Regs}

theorem registers (he : EnvValid c6iMetalLayout e) (ready : Ready w e x)
    (cert : Guard n (view x) (Output pc r x.cpu.external)) :
    Resume.PlanCost e sig (PC.protect (NicAdmin.ReadCheck w e sig)) n i x
      (fun j y => GroupSpan w e sig i x j y ∧ y.cpu.RIP = pc ∧ y.cpu.GPR = r) := by
  apply (groupRegisters (i := i) (sig := sig) he ready cert.direction
    (fun _ post => post.2.2)).weaken
  rintro j y ⟨part,u,⟨rip,regs,_⟩,mt⟩
  exact ⟨part,mt.pc.trans rip,mt.regs.trans regs⟩

def Skip (h q : Nat) (x : PlatformState) := h = q ∨ x.cpu.GPR[2] ≠ 2

theorem Code.select (code : Code p exit old head dst) (he : EnvValid c6iMetalLayout e)
    (ready : Ready w e x) (ip : x.cpu.RIP = p)
    (prev : x.cpu.GPR[old].toNat = h) (curr : x.cpu.GPR[head].toNat = q)
    (status : x.cpu.GPR[2] = 1 ∨ x.cpu.GPR[2] = 2)
    (lo : h ≤ q) (bound : q+16 < 0xffffffff) :
    Resume.Plan e sig (PC.protect (NicAdmin.ReadCheck w e sig)) i x
      (fun j y => GroupSpan w e sig i x j y ∧ y.cpu.GPR = x.cpu.GPR ∧
        ((Skip h q x ∧ y.cpu.RIP = exit) ∨
         (h ≠ q ∧ x.cpu.GPR[2] = 2 ∧ y.cpu.RIP = leaPc p))) := by
  have cmp := code.headGuard (v := view x) ip prev curr lo bound
  apply (registers (i := i) (sig := sig) he ready cmp).plan.bind
  rintro k a ⟨part,firstPc,regs⟩
  by_cases same : h = q
  · exact .here ⟨part,regs,.inl ⟨.inl same,firstPc.trans (ite_eq_left same)⟩⟩
  have st : a.cpu.GPR[2] = 1 ∨ a.cpu.GPR[2] = 2 := by rw [regs]; exact status
  have test := code.testGuard (v := view a) (firstPc.trans (ite_eq_right same)) st
  apply (registers (i := k) (sig := sig) he part.ready test).plan.weaken
  rintro j y ⟨tail,secondPc,after⟩
  have now : y.cpu.RIP = if x.cpu.GPR[2] ≠ 2 then exit else leaPc p := by
    change y.cpu.RIP = if a.cpu.GPR[2] ≠ 2 then exit else leaPc p at secondPc
    rw [regs] at secondPc
    exact secondPc
  refine ⟨part.trans tail,after.trans regs,?_⟩
  by_cases ok : x.cpu.GPR[2] = 2
  · exact .inr ⟨same,ok,now.trans (ite_eq_right (fun bad => bad ok))⟩
  exact .inl ⟨.inr ok,now.trans (ite_eq_left ok)⟩

def updated (r : Regs) (dst : BitVec 3) (q : Nat) : Regs :=
  Vector.set r (srcReg dst) (bump (q+16))

omit [Kernel.Proofs.NetworkConfig] in
theorem value (eq : x.cpu.GPR = updated r dst q) (bound : q+16 < 0xffffffff) :
    ((Source.reg dst).value (view x)).toNat = q+16 := by
  change (x.cpu.GPR[(srcReg dst).val].setWidth 32).toNat = _
  rw [eq,updated,Vector.getElem_set_self,BitVec.toNat_setWidth]
  change (q+16)%2^64%2^32 = q+16
  omega

omit [Kernel.Proofs.NetworkConfig] in
theorem base (code : Code p exit old head dst) (eq : y.cpu.GPR = updated x.cpu.GPR dst q)
    (bar : x.cpu.GPR[14] = 0xa8000040) : (view y).reg 14 = 0xa8000040 := by
  have dstReg := code.dstReg
  change y.cpu.GPR[14] = _
  rw [eq,updated,Vector.getElem_set_ne _ _ (by omega)]
  exact bar

structure Route (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (p exit : Addr) (dst : BitVec 3) (h q i : Nat) (x : PlatformState)
    (j : Nat) (y : PlatformState) : Prop where
  ready : Ready w e y
  pc : y.cpu.RIP = exit
  string : StringStep x y
  path : (Skip h q x ∧ y.cpu.GPR = x.cpu.GPR ∧ GroupSpan w e sig i x j y) ∨
    (h ≠ q ∧ x.cpu.GPR[2] = 2 ∧ y.cpu.GPR = updated x.cpu.GPR dst q ∧
      ∃ k a, GroupSpan w e sig i x k a ∧ a.cpu.RIP = storePc p ∧
        Credit w e sig exit (.reg dst) q k a j y)

theorem Code.plan (code : Code p exit old head dst) (he : EnvValid c6iMetalLayout e)
    (ready : Ready w e x) (ip : x.cpu.RIP = p)
    (prev : x.cpu.GPR[old].toNat = h) (curr : x.cpu.GPR[head].toNat = q)
    (status : x.cpu.GPR[2] = 1 ∨ x.cpu.GPR[2] = 2)
    (lo : h ≤ q) (bound : q+16 < 0xffffffff) (bar : x.cpu.GPR[14] = 0xa8000040) :
    Resume.Plan e sig (PC.protect (NicAdmin.ReadCheck w e sig)) i x
      (Route w e sig p exit dst h q i x) := by
  apply (code.select (i := i) (sig := sig) he ready ip prev curr status lo bound).bind
  rintro k a ⟨part,regs,⟨skip,pc⟩|⟨ne,ok,pc⟩⟩
  · exact .here ⟨part.ready,pc,part.string,.inl ⟨skip,regs,part⟩⟩
  have count : a.cpu.GPR[head].toNat = q := by rw [regs]; exact curr
  have cert := code.addGuard (v := view a) pc count bound
  apply (registers (i := k) (sig := sig) he part.ready cert).plan.bind
  rintro l z ⟨added,atStore,after⟩
  have data : z.cpu.GPR = updated x.cpu.GPR dst q := by
    change z.cpu.GPR = updated a.cpu.GPR dst q at after
    rw [regs] at after
    exact after
  have send := code.bar.planPC (i := l) (sig := sig) he added.ready atStore (base code data bar)
  apply (send.history.map (Q := PC.protect (NicAdmin.ReadCheck w e sig))
    (fun _ _ _ _ _ step => ⟨.inr (.inr (.inr step.1)),step.2⟩)).plan.weaken
  rintro j y ⟨span,_,post⟩
  have str := StringStep.through span (fun _ _ _ _ step => StringStep.bar step.1)
  exact ⟨post.ready,post.pc,(part.string.trans added.string).trans str,
    .inr ⟨ne,ok,post.regs.trans data,l,z,part.trans added,atStore,
      post.credit bound (value data bound)⟩⟩

end Kernel.Proofs.Direct.NicBar.Ack
