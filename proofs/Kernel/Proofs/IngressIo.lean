import Kernel.Proofs.IngressIoControl
import Kernel.Proofs.IngressIoRx
import Kernel.Proofs.IngressBridge

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.RunIngress
open X86.Machine Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution Kernel.Proofs.Checked.Ena
open Service (Both)
open scoped Service
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

openEnaInternals

variable {cfg : Ena.Config} {m n : Ram} {s : Kernel.Proofs.Checked.Ena.Step cfg m} {t : Kernel.Proofs.Checked.Ena.Step cfg n}

variable {w : InitialWorld} {d f : Ena.Device}

omit [Kernel.Proofs.NetworkConfig] in
private theorem RxSqLayout.resetting (h : RxSqLayout s.nic) (v : Nat) :
    RxSqLayout (reset s v).nic := by
  have clear (u : Kernel.Proofs.Checked.Ena.Step cfg m) (offs : List Nat) :
      (offs.foldl (fun a off => setReg a off 0) u).nic = u.nic := by
    apply List.foldlRecOn (motive := fun a : Kernel.Proofs.Checked.Ena.Step cfg m => a.nic = u.nic) _ _ rfl
    intro a prev off _
    rw [setReg,RunService.field_nic,prev]
  simp only [reset]
  split
  · rw [setReg,RunService.field_nic,clear]
    intro q base hq
    contradiction
  split
  · rw [setReg,RunService.field_nic]
    intro q base hq
    contradiction
  · exact h

omit [Kernel.Proofs.NetworkConfig] in
private theorem RxSqLayout.publish (h : RxSqLayout s.nic) (v : Nat) :
    RxSqLayout (ioNotify s false v).nic := by
  simp only [ioNotify,queue,Id.run,pure,Bool.false_eq_true,ite_false]
  split
  · rename_i q hq
    repeat' first | with_reducible exact h | split
    intro p base hp hb
    have eq : {q with posted := q.posted + _} = p := Option.some.inj hp
    subst p
    exact h q base hq hb
  · exact h

omit [Kernel.Proofs.NetworkConfig] in
private theorem RxSqLayout.event (h : RxSqLayout s.nic) (ev : MmioWriteEvent) :
    RxSqLayout (handle s ev).nic := by
  have armed : RxSqLayout (setReg s ev.offset sentinel.toNat).nic := by
    rw [setReg,RunService.field_nic]
    exact h
  simp only [handle]
  split
  · exact armed.resetting _
  repeat' first | with_reducible exact armed | with_reducible exact armed.publish _ | split
  all_goals exact armed

omit [Kernel.Proofs.NetworkConfig] in
theorem IoPair.prepare (h : IoMemory cfg m n) (dev : d.nonHash = f.nonHash)
    (i : Ena.Input) (inputs : ServiceInputs cfg d m i) :
    IoPair (prepareService cfg d m i (barEvents cfg m))
      (prepareService cfg f n i (barEvents cfg m)) := by
  have triggers : IoPair (DmaRun.captureStep cfg d m)
      ((barEvents cfg m).foldl handle (beginStep cfg f n)) ∧
      (RxSqLayout d → RxSqLayout (DmaRun.captureStep cfg d m).nic) := by
    unfold DmaRun.captureStep
    apply List.foldl_rel (r := fun s t => IoPair s t ∧ (RxSqLayout d → RxSqLayout s.nic))
      ⟨IoPair.init dev h,id⟩
    intro ev mem s t pair
    exact ⟨pair.1.trigger ev (fun hit => pair.2 (inputs.sq ev mem hit)),
      fun layout => RxSqLayout.event (s := s) (pair.2 layout) ev⟩
  have deferred := (triggers.1.control i inputs.aq).finish i inputs.pending
  unfold prepareService
  apply List.foldl_rel (r := IoPair) deferred
  intro off ho s t p
  apply p.repair
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ho
  rcases ho with rfl | rfl | rfl | rfl | rfl <;> decide

omit [Kernel.Proofs.NetworkConfig] in
theorem ioRelated {w : InitialWorld} {cfg : Ena.Config} {m n : Ram} {d f : Ena.Device}
    (hw : valid w) (dma : cfg.dma = c6iMetalLayout.nicDma) (bar : cfg.mmioBase = w.nicMmioBase)
    (dev : d.nonHash = f.nonHash)
    (mem : ∀ a, cfg.writable a → ¬ Excluded a → peek m a = peek n a)
    (back : ∀ a, Excluded a → (peek m a).isSome = (peek n a).isSome)
    (i : Ena.Input) (inputs : ServiceInputs cfg d m i) :
    IoRelated cfg (Kernel.Proofs.Checked.Ena.applyBar0Writes cfg d m i) (Kernel.Proofs.Checked.Ena.applyBar0Writes cfg f n i) := by
  have h : IoMemory cfg m n := by
    refine ⟨dma,bar.trans (nic_addr hw),mem,?_⟩
    intro a writable
    by_cases excluded : Excluded a
    · exact back a excluded
    · rw [mem a writable excluded]
  have out := (IoPair.prepare h dev i inputs).transmit i inputs.tx
  unfold Kernel.Proofs.Checked.Ena.applyBar0Writes
  rw [← h.events]
  exact ⟨out.dev,rfl,congrArg List.reverse out.tx,out.log⟩

variable {I : Invariant} {J : Strengthening} {e : PlatformEnv} {rx : Rx}
  {sig : SignalSchedule} {b x y : PlatformState} {k : Nat} {t u : BusCpu}

theorem Context.ioRelated (h : Context I J w e rx sig b k x y)
    (left : BusStep e (raiseSignal (sig k) x) t)
    (back : ∀ a, Excluded a → (peek t.external.ram a).isSome = (peek n a).isSome)
    (cpu : ∀ a, x.nic.cfg.writable a → ¬ Excluded a → RxPair.CpuByte x y t.external.ram n a) :
    IoRelated x.nic.cfg
      (Kernel.Proofs.Checked.Ena.applyBar0Writes x.nic.cfg x.nic.dev t.external.ram (e.nicInput k))
      (Kernel.Proofs.Checked.Ena.applyBar0Writes x.nic.cfg y.nic.dev n (e.nicInput k)) := by
  have boot := entry h.left.initial
  have dev := congrArg NicState.dev h.pair.nic
  refine RunIngress.ioRelated (w := w) h.left.initial.1 ?_ ?_ dev ?_ back _ (h.serviceInputs left)
  · rw [h.left.cfg]
    exact boot.dma
  · rw [h.left.cfg]
    exact boot.bar
  · intro a hw outside
    exact (cpu a hw outside).elim id
      (fun same => same.1.trans ((h.pair.ram.1 a outside).trans same.2.symm))

theorem Context.effectsOfCpu (h : Context I J w e rx sig b k x y)
    (left : BusStep e (raiseSignal (sig k) x) t)
    (back : ∀ a, Excluded a → (peek t.external.ram a).isSome = (peek u.external.ram a).isSome)
    (cpu : ∀ a, ¬ Excluded a ∨ Kernel.Proofs.Checked.LiveAcceptedRxByte (accept w) e sig b k a →
      RxPair.CpuByte x y t.external.ram u.external.ram a)
    (ring : t.CPL = u.CPL) (user : t.CPL = 3 → {t with external := u.external} = u)
    (reads : extractNewPortReads (raiseSignal (sig k) x).cpu.traceEventsRev.length t.traceEventsRev =
      extractNewPortReads (raiseSignal (sig k) y).cpu.traceEventsRev.length u.traceEventsRev)
    (writes : extractNewPortWrites (raiseSignal (sig k) x).cpu.traceEventsRev.length t.traceEventsRev =
      extractNewPortWrites (raiseSignal (sig k) y).cpu.traceEventsRev.length u.traceEventsRev)
    (uart : t.external.writesRev = u.external.writesRev)
    (extra : J w e rx sig b (k+1) (complete e (raiseSignal (sig k) x) t).1
      (complete (withRx e rx) (raiseSignal (sig k) y) u).1) :
    Effects J w e rx sig b k x y t u :=
  h.effects left (h.ioRelated left back (fun a _ outside => cpu a (.inl outside)))
    cpu ring user reads writes uart extra

end Kernel.Proofs.Direct.RunIngress
