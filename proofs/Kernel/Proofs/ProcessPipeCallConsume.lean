import Kernel.Proofs.ProcessPipeCallStore
import Kernel.Proofs.PlanCost

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ProcessPipeCall
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Proofs.Direct.PrepCopy
open Kernel.Proofs.Direct.ProcessRings (Advance Lower Quiet)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 450000

def HeadStep (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (p : ProcessView.Rings.Pipe) (n : Nat) : Check := fun t a c o =>
  ∃ D J x, SlotModel.HighCert.TrapWitness D J w e sig t a c o x 0x20265b headOp ∧
    x.regs[12] = Pipe.countAddr (row p) ∧
    x.regs[0].setWidth 32 = Pipe.newHead (row p) n x.ram ∧
    0 < n ∧ n ≤ (Pipe.count x.ram (row p)).toNat ∧ n ≤ 4096

def CountStep (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (p : ProcessView.Rings.Pipe) (n : Nat) : Check := fun t a c o =>
  ∃ D J x, SlotModel.HighCert.TrapWitness D J w e sig t a c o x 0x202660 countOp ∧
    x.regs[12] = Pipe.countAddr (row p) ∧ x.regs[3] = bump n ∧
    n ≤ (Pipe.count x.ram (row p)).toNat

def CountPath (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (p : ProcessView.Rings.Pipe) (n : Nat) : Check := fun t a c o =>
  SlotModel.Trap.Interruption w e sig t a c o ∨ CountStep w e sig p n t a c o

def CountPlan (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (p : ProcessView.Rings.Pipe) (n t : Nat) (a : PlatformState) : Prop :=
  Resume.Plan e sig (CountPath w e sig p n) t a
    (fun _ c => c.cpu.RIP = 0x202664 ∧ c.cpu.Event_Blocked.NMI_BLOCKED = false)

inductive Consume (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (b : PlatformState) (t : Nat) (p : ProcessView.Rings.Pipe) : Prop where
  | head {n : Nat} {o : StepObs} :
      HeadStep w e sig p n t (traceWith e sig b t) (traceWith e sig b (t+1)) o →
      CountPlan w e sig p n (t+1) (traceWith e sig b (t+1)) → Consume w e sig b t p
  | lower {n u : Nat} {r o : StepObs} :
      HeadStep w e sig p n u (traceWith e sig b u) (traceWith e sig b (u+1)) r →
      Span e sig (SlotModel.Trap.Interruption w e sig)
        (u+1) (traceWith e sig b (u+1)) t (traceWith e sig b t) →
      CountStep w e sig p n t (traceWith e sig b t) (traceWith e sig b (t+1)) o →
      Consume w e sig b t p

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {s : TraceStates}
  {j k n t u : Nat} {b a c : PlatformState} {o : StepObs} {p : ProcessView.Rings.Pipe}

theorem HeadStep.advance (h : HeadStep w e sig p n t (s t) (s (t+1)) o) :
    (s t).cpu.CPL = 0 ∧ (s t).cpu.RIP = 0x20265b ∧
    (s t).cpu.GPR[12].toNat = (ProcessView.Rings.base p + 16).toNat ∧
    (s (t+1)).cpu.RIP = 0x202660 ∧ (s (t+1)).cpu.Event_Blocked.NMI_BLOCKED = false ∧
    Advance s t p n := by
  obtain ⟨_,_,_,step,reg,v,pos,le,cap⟩ := h
  exact headRetired step reg v pos le cap

theorem CountStep.lower (h : CountStep w e sig p n t (s t) (s (t+1)) o) :
    (s t).cpu.CPL = 0 ∧ (s t).cpu.RIP = 0x202660 ∧
    (s t).cpu.GPR[12].toNat = (ProcessView.Rings.base p + 16).toNat ∧
    (s (t+1)).cpu.RIP = 0x202664 ∧ Lower s t p n := by
  obtain ⟨_,_,_,step,reg,len,le⟩ := h
  exact countRetired step reg len le

theorem countSplit (path : Span e sig (CountPath w e sig p n) j a k c) :
    Span e sig (SlotModel.Trap.Interruption w e sig) j a k c ∨
      ∃ t x y o, t < k ∧ Span e sig (SlotModel.Trap.Interruption w e sig) j a t x ∧
        Edge e sig t x y o ∧ CountStep w e sig p n t x y o := by
  induction path with
  | zero => exact .inl (.zero _ _)
  | @snoc i x y o _ edge chk ih =>
    rcases ih with before | ⟨t,d,f,r,lt,before,atT,step⟩
    · rcases chk with irq | sub
      · exact .inl (before.snoc edge irq)
      exact .inr ⟨i,x,y,o,by omega,before,edge,sub⟩
    exact .inr ⟨t,d,f,r,by omega,before,atT,step⟩

theorem pauseLe (path : Span e sig (SlotModel.Trap.Interruption w e sig) j a k c) :
    j ≤ k := path.fold (fun t _ => j ≤ t) (Nat.le_refl _) fun _ _ _ _ le _ _ => by omega

theorem CountPlan.through (h : CountPlan w e sig p n j (traceWith e sig b j))
    (cov : CoveredPrefix e sig b j) (le : j ≤ k)
    (pc : (traceWith e sig b j).cpu.RIP = 0x202660)
    (free : (traceWith e sig b j).cpu.Event_Blocked.NMI_BLOCKED = false) :
    ∃ t, j ≤ t ∧ t ≤ k ∧
      Span e sig (SlotModel.Trap.Interruption w e sig) j (traceWith e sig b j)
        t (traceWith e sig b t) ∧
      (t < k → CountStep w e sig p n t (traceWith e sig b t)
        (traceWith e sig b (t+1)) (obsWith e sig b t)) := by
  obtain ⟨l,c,path,hi,done⟩ :
      ∃ l c, Span e sig (CountPath w e sig p n) j (traceWith e sig b j) l c ∧
        l ≤ k ∧ (l < k → c.cpu.RIP = 0x202664 ∧ c.cpu.Event_Blocked.NMI_BLOCKED = false) := by
    rcases Resume.Plan.until h le with ⟨l,c,path,hi,done⟩ | ⟨c,path⟩
    · exact ⟨l,c,path,hi,fun _ => done⟩
    exact ⟨k,c,path,Nat.le_refl _,fun hk => (Nat.lt_irrefl k hk).elim⟩
  rcases countSplit path with pauses | ⟨t,x,y,o,lt,pauses,edge,sub⟩
  · have same := (pauses.traced rfl cov).2.1
    refine ⟨l,pauseLe pauses,hi,by rw [same]; exact pauses,?_⟩
    intro early
    have atCount := (pauseWindow rfl cov pc free pauses).1 (done early).2
    rw [(done early).1] at atCount
    contradiction
  obtain ⟨covered,atX,_⟩ := pauses.traced rfl cov
  obtain ⟨_,atY,obs⟩ := edge.actual atX covered
  exact ⟨t,pauseLe pauses,by omega,by rw [atX]; exact pauses,
    fun _ => by rw [atX,atY,obs]; exact sub⟩

end Kernel.Proofs.Direct.ProcessPipeCall
