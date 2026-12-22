import Kernel.Proofs.ProcessPipeFreshEntry
import Kernel.Proofs.ProcessPipeCallPark
import Kernel.Proofs.AssemblyPipeEffects

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ProcessPipeCall
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.ProcessView hiding Frame
open Kernel.Spec.Guarantees.Definitions
open NetRun.DenialVisit (PhysicalEntry LiveQueueVisits)
open SlotModel.SysTransition
open RunGuardCold (StrongParkTick mxcsrSpan)
open RunGuardCold.Fresh (Tick Replied readFinish finishOf writeDone)
open Kernel.Proofs.KernelObjects.Dispatch (kBlock)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 750000
set_option pp.structureInstances false

def FreshPairing : Prop :=
  ∀ {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {n k : Nat} {b : PlatformState}
    {J : Addr → UInt8 → Prop} {T : Check} {R : Resume.Post}
    (base : PlatformState), Resume.PlanCost e sig T n k b R →
    (∀ {t a c o}, T t a c o →
      CodeCheck (fun _ => False) J w e sig (TameKcR True (NonRow ParkKeep) e sig) t a c o) →
    restricted w b.cpu.external → valid w →
    (∀ p v, J p v → ¬ Direct.HighCert.Dma p) →
    (∀ p v, J p v → ¬ NicMemory Kernel.Spec.PinnedKernel.pinnedKernel w p) →
    Resume.PlanCost e sig (fun t x y o => T t x y o ∧ StrongParkTick w e sig base t x y o)
      n k b (fun l c => (Span e sig T k b l c ∧ k+n ≤ l ∧ R l c) ∧ restricted w c.cpu.external)

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b : PlatformState} {j u r m n : Nat} {ip : Addr} {i : Slot} {wr : Bool}
  {P : Check} {Q : Resume.Post}

theorem freshPair (pair : FreshPairing)
    (route : DispatchRoute w e sig b j i ip u (traceWith e sig b u))
    (entry : PhysicalEntry LiveQueueVisits w e sig b j i)
    (path : Resume.PlanCost e sig P m u (traceWith e sig b u) Q)
    (check : ∀ t a c o, P t a c o →
      CodeCheck (fun _ => False) (handlerStores w i wr) w e sig
        (TameKcR (i ≠ 0) (NonRow PhysKeep) e sig) t a c o) :
    Resume.PlanCost e sig (fun t a c o => P t a c o ∧ Tick w e sig b t a c o)
      m u (traceWith e sig b u) Q := by
  obtain ⟨hm,root⟩ := route.context entry
  have hw := entry.here.boot.1
  have carry := costCarry (X := fun t x _ _ => ReadsAt e sig t x)
    (H := fun _ x => x.cpu.CR3 = c6iMetalLayout.slotPml4 i) path root (by
      intro t x y o _ hit cr
      have code := check t x y o hit
      refine ⟨?_,code.control.1.kept.root.trans cr⟩
      by_cases zero : i = 0
      · apply reads_service
        intro slot active
        rw [(SlotModel.Kept.raise x (sig t)).root,cr,Direct.Schedule.active_slot] at active
        exact (Option.some.inj active).symm.trans zero
      exact code.check.2 zero)
  have dma : ∀ q v, handlerStores w i wr q v → ¬ Direct.HighCert.Dma q := by
    cases wr
    · exact slotStores_dma
    exact fun q v hp => PoolLog.not_dma (w := w) (p := q) (v := v) hp
  have nic : ∀ q v, handlerStores w i wr q v → ¬ NicMemory Kernel.Spec.PinnedKernel.pinnedKernel w q := by
    cases wr
    · exact slotStores_nic hw
    exact fun q v hp => PoolLog.not_nic hw (p := q) (v := v) hp
  have paired := pair (J := handlerStores w i wr) b carry (by
    intro t a c o hit
    have code := check t a c o hit.1
    exact ⟨⟨code.control,⟨fun q v mem hp => code.check.1.1 q v mem ⟨hp.1.phys,hp.2⟩,
      code.check.1.2⟩,fun _ => hit.2⟩,code.skip⟩) hm hw dma nic
  exact (paired.map (Q := fun t a c o => P t a c o ∧ Tick w e sig b t a c o)
    fun _ _ _ _ _ hit => ⟨hit.1.1,.inr (.inr hit.2)⟩).weaken fun out => out.1.2.2.1

theorem freshAttemptFrame
    (route : DispatchRoute w e sig b j i ip u (traceWith e sig b u))
    (entry : PhysicalEntry LiveQueueVisits w e sig b j i)
    (call : IssuedCall w e sig b j i n ip)
    (num : (regRax (Checked.Execution.traceWith e sig b j).cpu).toNat = scalar wr)
    (output : SlotModel.HighCert.TrapResult (fun _ => False) w e (traceWith e sig b u)
      (handlerPost w (traceWith e sig b u) i wr (freshStack wr) 0x200cae) (traceWith e sig b r) ∧
        Direct.SysTransition.kernelCode (traceWith e sig b r).cpu.CS) :
    AttemptFrame i (traceWith e sig b j) (traceWith e sig b r) := by
  have source := (route.input entry call num).source
  have hw := entry.here.boot.1
  have hand : AttemptFrame i (traceWith e sig b u) (traceWith e sig b r) := by
    have res := output.1
    cases wr
    · simp only [Bool.false_eq_true,ite_false,freshStack,handlerPost] at source res
      exact readAttemptFrame hw source.2.1 res
    simp only [ite_true,freshStack,handlerPost] at source res
    exact writeAttemptFrame hw source res
  have sim := ProcessBoundary.replay (sig := sig) entry.here.boot
  have before (v : Slot) : Frame (UserState.Reads v) (traceWith e sig b j).cpu.external
      (traceWith e sig b u).cpu.external := by
    rw [sim.state ((sim.covered.mpr call.covered).mono (Nat.le_succ _))]
    exact route.reads entry call v
  exact ⟨fun block => (before i).trans (hand.blocked block),
    fun v ne => (before v).trans (hand.peer v ne)⟩

theorem freshFinish
    (route : DispatchRoute w e sig b j i ip u (traceWith e sig b u))
    (entry : PhysicalEntry LiveQueueVisits w e sig b j i)
    (call : IssuedCall w e sig b j i n ip)
    (num : (regRax (Checked.Execution.traceWith e sig b j).cpu).toNat = scalar wr)
    (check : ∀ t a c o, P t a c o →
      CodeCheck (fun _ => False) (handlerStores w i wr) w e sig
        (TameKcR (i ≠ 0) (NonRow PhysKeep) e sig) t a c o)
    (path : Span e sig (fun t a c o => P t a c o ∧ Tick w e sig b t a c o)
      u (traceWith e sig b u) r (traceWith e sig b r))
    (output : SlotModel.HighCert.TrapResult (fun _ => False) w e (traceWith e sig b u)
      (handlerPost w (traceWith e sig b u) i wr (freshStack wr) 0x200cae) (traceWith e sig b r) ∧
        Direct.SysTransition.kernelCode (traceWith e sig b r).cpu.CS) :
    let s := traceWith e sig b
    Replied w e sig b j i ip r (s r) ∧
      ((s r).cpu.GPR[0] = kBlock → Frame (UserState.Reads i)
        (s j).cpu.external (s r).cpu.external) := by
  have source := (route.input entry call num).source
  have frame := freshAttemptFrame route entry call num output
  obtain ⟨_,_,pre,ent,hist,rd,kc,kp,dk,_,_,fresh,hd,mt⟩ := route
  rw [num] at hd
  have ticks := path.map (Q := Tick w e sig b) fun _ _ _ _ _ s => s.2
  have secure := path.map (Q := SlotModel.HighCert.TrapSecure (fun _ => False)
      (handlerStores w i wr) w e sig) fun _ _ _ _ _ s => (check _ _ _ _ s.1).control.1
  have mx := mxcsrSpan path fun s => (check _ _ _ _ s.1).check.1.2
  obtain ⟨res,kc2⟩ := output
  cases wr
  · simp only [Bool.false_eq_true,ite_false,freshStack,handlerPost,handlerStores,scalar]
      at res secure hd
    exact ⟨readFinish entry.src call pre ent hist rd kc kp dk fresh hd mt ticks secure mx res kc2,
      frame.blocked⟩
  simp only [ite_true,freshStack,handlerPost,handlerStores,scalar] at source res secure hd
  exact ⟨finishOf entry.src call pre ent hist rd kc kp dk fresh hd mt ticks secure mx res
    (fun _ out => writeDone rfl source out) kc2,frame.blocked⟩

end Kernel.Proofs.Direct.ProcessPipeCall
