import Kernel.Proofs.RunIngressRx
import Kernel.Proofs.Device
import Kernel.Spec.Guarantees.AwsInterruptProfile

namespace Kernel.Proofs.Direct.RunIngress
open X86.Machine Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Guarantees.Definitions Kernel.Proofs.Checked.Execution
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

abbrev Excluded := IngressPrivateByte Kernel.Spec.PinnedKernel.pinnedKernel awsInterruptProfile

theorem slot_public (i : Fin 16) {a : Addr} (slot : (c6iMetalLayout.slotRange i).contains a) :
    ¬ Excluded a := by
  have high : ∀ j : Fin 16, 0x1a00000 ≤ (c6iMetalLayout.slotRange j).base.toNat := by
    unfold LayoutConfig.slotRange c6iMetalLayout
    decide
  have lo := Nat.le_trans (high i) slot.1
  rintro (⟨dma,_⟩ | ⟨stack,_⟩ | ⟨_,cq,_⟩)
  · exact Nat.not_lt.mpr lo dma.2
  · change _ ∧ a.toNat < 0x1209000 at stack
    omega
  · change a.toNat < 0x1606000 at cq
    omega

def LastWrite (ws : List Ena.DmaWrite) (a : Addr) (v : UInt8) : Prop :=
  ∃ (pre : List Ena.DmaWrite) (cause : Ena.DmaCause) (post : List Ena.DmaWrite),
    ws = pre ++ ⟨cause,a,v⟩ :: post ∧ ∀ d ∈ post, d.addr ≠ a

variable {a : Addr} {ws : List Ena.DmaWrite} {v : UInt8} {o p : StepObs}

theorem written_last (h : Written o a) : ∃ v, LastWrite o.deviceJournal a v := by
  unfold Written at h
  generalize o.deviceJournal = ws at *
  induction ws with
  | nil =>
    obtain ⟨d,mem,_⟩ := h
    contradiction
  | cons d rest ih =>
    by_cases tail : ∃ w ∈ rest, w.addr = a
    · obtain ⟨v,pre,cause,post,eq,free⟩ := ih tail
      exact ⟨v,d :: pre,cause,post,congrArg (d :: ·) eq,free⟩
    · obtain ⟨w,hw,addr⟩ := h
      rcases List.mem_cons.mp hw with hwd | hw
      · subst w
        subst a
        exact ⟨d.value,[],d.cause,rest,rfl,fun u hu eq => tail ⟨u,hu,eq⟩⟩
      · exact False.elim (tail ⟨w,hw,addr⟩)

theorem replay_miss (m : Ram) (h : ∀ d ∈ ws, d.addr ≠ a) :
    peek (Ena.replayWrites m ws) a = peek m a := by
  induction ws generalizing m with
  | nil => rfl
  | cons d rest ih =>
    change peek (Ena.replayWrites (PhysicalMemory.write m d.addr d.value) rest) a = _
    rw [ih _ (fun u hu => h u (List.mem_cons.mpr (.inr hu))),peek_write,
      ite_eq_right (h d (List.mem_cons.mpr (.inl rfl)))]

theorem LastWrite.read (h : LastWrite ws a v) (m : Ram) :
    peek (Ena.replayWrites m ws) a = some v := by
  obtain ⟨pre,cause,post,rfl,free⟩ := h
  unfold Ena.replayWrites
  rw [List.foldl_append]
  change peek (Ena.replayWrites (PhysicalMemory.write (Ena.replayWrites m pre) a v) post) a = _
  rw [replay_miss _ free,peek_write,ite_eq_left rfl]

def SameWrite (o p : StepObs) (a : Addr) : Prop :=
  ∃ v, LastWrite o.deviceJournal a v ∧ LastWrite p.deviceJournal a v

theorem Delivered.written {accept k g} (h : Delivered accept k o a g) : Written o a :=
  ⟨_,h.2.2,rfl⟩

def ByteStep (x y : PlatformState) (m n : Ram) (o p : StepObs) (a : Addr) : Prop :=
  SameWrite o p a ∨
    (¬ Written o a ∧ ¬ Written p a ∧
      (peek m a = peek n a ∨ (peek m a = peek x.cpu.external a ∧ peek n a = peek y.cpu.external a)))

variable {e : PlatformEnv} {sig : SignalSchedule} {b x y x' y' : PlatformState}
variable {m n : Ram} {k : Nat} {accept : ByteArray → Bool}

theorem SameWrite.replay (h : SameWrite o p a) (m n : Ram) :
    peek (Ena.replayWrites m o.deviceJournal) a = peek (Ena.replayWrites n p.deviceJournal) a := by
  obtain ⟨v,l,r⟩ := h
  exact (l.read m).trans (r.read n).symm

theorem ByteStep.replay (h : ByteStep x y m n o p a)
    (old : peek x.cpu.external a = peek y.cpu.external a) :
    peek (Ena.replayWrites m o.deviceJournal) a = peek (Ena.replayWrites n p.deviceJournal) a := by
  rcases h with written | ⟨left,right,cpu⟩
  · exact written.replay m n
  · rw [replay_miss m (fun d hd eq => left ⟨d,hd,eq⟩),
      replay_miss n (fun d hd eq => right ⟨d,hd,eq⟩)]
    exact cpu.elim id (fun h => h.1.trans (old.trans h.2.symm))

structure MemoryStep (accept : ByteArray → Bool) (e : PlatformEnv) (sig : SignalSchedule)
    (b : PlatformState) (k : Nat) (x y : PlatformState) (m n : Ram) (o p : StepObs)
    (after : NicState) : Prop where
  outside : ∀ a, ¬ Excluded a → ByteStep x y m n o p a
  fresh : ∀ a g, Delivered accept k o a g → ¬ RxBufferPosted after g.id →
    SameWrite o p a
  retained : ∀ a g, Live accept e sig b k a g →
    ¬ Kernel.Proofs.Checked.RxBufferPostedMidStep e (raiseSignal (sig k) x) g.id → ¬ RxBufferPosted after g.id →
    ByteStep x y m n o p a

def Memory (accept : ByteArray → Bool) (e : PlatformEnv) (sig : SignalSchedule)
    (b : PlatformState) (k : Nat) (x y : PlatformState) : Prop :=
  AgreeOutside Excluded x.cpu.external y.cpu.external ∧
  AgreeOn (Kernel.Proofs.Checked.LiveAcceptedRxByte accept e sig b k) x.cpu.external y.cpu.external

theorem Memory.init : Memory accept e sig b 0 b b :=
  ⟨fun _ _ => rfl,fun _ _ => rfl⟩

theorem Memory.step (old : Memory accept e sig b k x y)
    (cov : CoveredPrefix e sig b k) (atK : traceWith e sig b k = x)
    (edge : Edge e sig k x x' o)
    (left : Ena.replayWrites m o.deviceJournal = x'.cpu.external)
    (right : Ena.replayWrites n p.deviceJournal = y'.cpu.external)
    (update : MemoryStep accept e sig b k x y m n o p x'.nic) :
    Memory accept e sig b (k+1) x' y' := by
  unfold Memory
  rw [← left,← right]
  refine ⟨fun a ha => (update.outside a ha).replay (old.1 a ha),?_⟩
  intro a ha
  obtain ⟨g,live⟩ := live_iff.mp ha
  obtain ⟨endFree,new | ⟨prev,midFree⟩⟩ := (live_edge cov atK edge).mp live
  · exact (update.fresh a g new endFree).replay m n
  · exact (update.retained a g prev midFree endFree).replay
      (old.2 a (live_iff.mpr ⟨g,prev⟩))

theorem replay_complete {t : BusCpu} (step : BusStep e x t) :
    Ena.replayWrites t.external.ram (complete e x t).2.deviceJournal =
      (complete e x t).1.cpu.external := by
  obtain ⟨_,_,ram,_,_,_,replay,_⟩ := cpu_retirement step.retire
  rw [Option.some.inj (step.ram.symm.trans ram)]
  exact replay

end Kernel.Proofs.Direct.RunIngress
