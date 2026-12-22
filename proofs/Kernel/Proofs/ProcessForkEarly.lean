import Kernel.Proofs.FamilyForkDriverReplay
import Kernel.Proofs.ProcessFilesRefusal

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ProcessFiles
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Proofs.Direct.ProcessRun
open SlotModel.SysTransition (AtDispatchEntry IssuedCall PidStep Origin Fresh Rejected)
open SlotModel.SysTransition.Driver
open SlotModel.ProcessRun (forkRoleZero forkRejected fork_counter pidFull)
open Direct.LoaderBoundary (AvoidCert)
set_option autoImplicit false
set_option maxRecDepth 40000
set_option maxHeartbeats 3000000

copy_replay Kernel.Proofs.FileDriver [
  Kernel.Proofs.Direct.NetRun.Pid.Checked =>
    Kernel.Proofs.Direct.SlotModel.SysTransition.Driver.Framed.FilePC.Mark,
  Kernel.Proofs.Direct.NetRun.Pid.stamp =>
    Kernel.Proofs.Direct.SlotModel.SysTransition.Driver.Framed.FilePC.stamp
] in Kernel.Proofs.Direct.SlotModel.ProcessRun.ForkFramed.fork_route
     Kernel.Proofs.Direct.SlotModel.ProcessRun.ForkFramed.forkCompareSafe
     Kernel.Proofs.Direct.SlotModel.ProcessRun.ForkFramed.forkDenySafe
     Kernel.Proofs.Direct.SlotModel.ProcessRun.ForkFramed.forkFullSafe

open Kernel.Proofs.FileDriver.Kernel.Proofs.Direct.SlotModel.ProcessRun.ForkFramed

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {j n t : Nat}
  {s : TraceStates} {b c : PlatformState} {p : Fin 16} {ip v : Addr} {x : View}

def ForkRefusal (p : Fin 16) (x : View) (v : Addr) (z : View) : Prop :=
  ∃ y, Fresh p x y ∧ Rejected y 0x200cae v z

theorem forkDeniedEarly (o : Origin s j p ip x) (nr : regRax (s j).cpu = 22)
    (closed : field (s j) p lm.procCanForkOff = 0) :
    Framed.FilePC.Proof 187 x (ForkRefusal p x 0xffffffffffffffff) := by
  apply AvoidCert.bind (k := 4) (fork_route o nr)
  rintro u ⟨target,y,f,keep,mem⟩
  have sp : u.regs[4] = 0x123ff18 := (keep 4 (by decide) (by decide)).trans f.spAt
  have arg : u.regs[7] = entryAddr p := (keep 7 (by decide) (by decide)).trans f.proc
  have zero : memLoad u.ram (fieldAddr p 712) 32 = 0 := by
    rw [forkRoleZero o f mem,closed]
    rfl
  have ret : memLoad u.ram 0x123ff18 64 = 0x200cae := by
    rw [mem,← f.spAt]
    exact f.toCaller.returnWord
  apply AvoidCert.atPc target
  apply AvoidCert.bind (k := 2) (forkCompareSafe _ _ _ p arg)
  rintro _ rfl
  unfold tested
  rw [ite_eq_left zero]
  apply (forkDenySafe _ _ _ sp ret).weaken
  intro z d
  exact ⟨y,f,forkRejected f keep mem d⟩

theorem forkFullEarly (o : Origin s j p ip x) (nr : regRax (s j).cpu = 22)
    (can : field (s j) p lm.procCanForkOff ≠ 0)
    (full : pidFull x.ram) :
    Framed.FilePC.Proof 189 x (ForkRefusal p x 0xfffffffffffffff5) := by
  apply AvoidCert.bind (k := 6) (fork_route o nr)
  rintro u ⟨target,y,f,keep,mem⟩
  have sp : u.regs[4] = 0x123ff18 := (keep 4 (by decide) (by decide)).trans f.spAt
  have arg : u.regs[7] = entryAddr p := (keep 7 (by decide) (by decide)).trans f.proc
  have nz : memLoad u.ram (fieldAddr p 712) 32 ≠ 0 := by
    rw [forkRoleZero o f mem]
    intro h
    exact can (UInt32.toBitVec_inj.mp (h.trans rfl))
  have ret : memLoad u.ram 0x123ff18 64 = 0x200cae := by
    rw [mem,← f.spAt]
    exact f.toCaller.returnWord
  have full' : pidFull u.ram := by
    unfold pidFull at *
    rw [fork_counter (f.callFrame (z := u) mem (Direct.Matches.refl u))]
    exact full
  apply AvoidCert.atPc target
  apply (forkFullSafe _ _ _ p arg nz sp ret full').weaken
  intro z d
  exact ⟨y,f,forkRejected f keep mem d⟩

def ForkRefusedAt (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (b : PlatformState) (j : Nat) (p : Fin 16) (ip v : Addr) : Resume.Post := fun t c =>
  ∃ k a, Span e sig (PidStep w e sig) (j+1) (traceWith e sig b (j+1)) k a ∧
    AtDispatchEntry w e sig b j p ip k a ∧
    Span e sig (Framed.Step w e sig) k a t c ∧
    SlotModel.Selected w e p c ∧ SlotModel.Kept a c ∧ SlotModel.DataKept a c ∧
    ∃ z, ForkRefusal p (view a) v z ∧ Matches z (view c)

theorem ForkRefusedAt.result (h : ForkRefusedAt w e sig b j p ip v t c) :
    c.cpu.CPL = 0 ∧ c.cpu.RIP = 0x200cae ∧ c.cpu.GPR[0] = v := by
  obtain ⟨_,_,_,_,_,sel,_,_,_,⟨_,_,rej⟩,mt⟩ := h
  refine ⟨sel.ready.core.priv,mt.pc.trans rej.pc,?_⟩
  change (view c).regs[0] = _
  rw [mt.regs]
  exact rej.value

theorem forkRefusedPlan {cost : Nat} (call : IssuedCall w e sig b j p n ip)
    (cert : ∀ {k a}, AtDispatchEntry w e sig b j p ip k a →
      Framed.FilePC.Proof cost (view a) (ForkRefusal p (view a) v)) :
    Resume.PrefixPlan e sig (Prior (Framed.Prefix w e sig)) (j+1) (traceWith e sig b (j+1))
      (ForkRefusedAt w e sig b j p ip v) := by
  obtain ⟨_,_,first⟩ := entry call
  apply (first.history.toPrefix.map (Q := Prior (Framed.Prefix w e sig))
    (fun _ _ _ _ _ s => ⟨.inl s.1,
      (SlotModel.TrapLanding.Debug.Physical.priv s.1.1.1.1.1.1).1,s.2.2⟩)).bind
  rintro k a ⟨pre,_,ent⟩
  have plan := Framed.FilePC.follow (k := k) (sig := sig) call.env ent.selected (cert ent) (.refl _)
  apply (plan.history.toPrefix.map (Q := Prior (Framed.Prefix w e sig))
    (fun _ _ _ _ _ s => ⟨.inr s.1,s.1.1.1.1.request.kernel.priv.1,s.2.2⟩)).weaken
  rintro t c ⟨steps,_,post⟩
  refine ⟨k,a,?_,ent,steps.map (fun _ _ _ _ _ h => h.1),post⟩
  exact pre.map fun _ _ _ _ _ h => .inl h.1.1.1

end Kernel.Proofs.Direct.ProcessFiles
