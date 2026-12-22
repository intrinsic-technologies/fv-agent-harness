import Kernel.Proofs.HighCopyTransport
import Kernel.Proofs.PrefixPlanBasic
import Kernel.Proofs.ProcessRunFrame
import Kernel.Proofs.LoaderSpanRelocate
import Kernel.Proofs.MacLogJournal

namespace Kernel.Proofs.Direct.HighCopy
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Definitions Kernel.Spec.Elf
open ProcessRun (lm)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {art : KernelArtifact}
variable {s : TraceStates} {j k t nr : Nat} {b a c : PlatformState} {o : StepObs}
variable {J : Addr → UInt8 → Prop} {R : Resume.Post}

def serviceBytes (p : Addr) : Prop :=
  Window 0x20d1f0 4 p ∨ Window (0x20d210 + 688) 28 p

structure ServiceFrame (a c : PlatformState) : Prop where
  root : c.cpu.CR3 = a.cpu.CR3
  words : Frame serviceBytes a.cpu.external c.cpu.external

theorem ServiceFrame.of_log (hw : valid w)
    (cpu : MacLog.Replays e (raiseSignal (sig k) a))
    (edge : Edge e sig k a c o) (dma : a.nic.cfg.dma = c6iMetalLayout.nicDma)
    (bar : a.nic.cfg.mmioBase = w.nicMmioBase) (root : c.cpu.CR3 = a.cpu.CR3)
    (skip : ∀ p v, (p,v) ∈ storesAt e (raiseSignal (sig k) a) → ¬ serviceBytes p) :
    ServiceFrame a c := by
  refine ⟨root,?_⟩
  intro p hp
  apply cpu.unchangedRead edge dma bar
  · intro hit
    apply SlotModel.Workspace.device hw hit
    unfold serviceBytes Window at hp
    exact .inl ⟨by omega,by omega⟩
  · exact MacLog.select.empty.mpr fun v hit => skip p v hit hp

theorem ServiceFrame.field (h : ServiceFrame a c) {off : Nat}
    (lo : 688 ≤ off) (hi : off ≤ 712) : ProcessRun.FieldEq a c 0 off := by
  have incl : Inside serviceBytes (ProcessRun.fieldAddr 0 off) 4 := by
    unfold Inside
    rw [ProcessRun.field_nat _ (by omega)]
    change 0x20d210 + 912 * 0 + off + 4 ≤ 2^30 ∧ 0x100000 ≤ 0x20d210 + 912 * 0 + off ∧ _
    refine ⟨by omega,by omega,?_⟩
    intro p hp hq
    right
    unfold Window
    change 0x20d210 + 912 * 0 + off ≤ p.toNat at hp
    change p.toNat < 0x20d210 + 912 * 0 + off + 4 at hq
    omega
  exact LoaderSpan.word32 h.words _ incl.byte

theorem ServiceFrame.next (h : ServiceFrame (s k) (s (k+1)))
    (prev : Transport.service lm s k) : Transport.service lm s (k+1) := by
  obtain ⟨original,active,current⟩ := prev
  refine ⟨ProcessRun.extend_boot original ?_ ?_,?_,?_⟩
  · have eq : ProcessRun.FieldEq (s k) (s (k+1)) 0 lm.procStateOff :=
      h.field (by decide) (by decide)
    unfold ProcessRun.FieldEq ProcessRun.field at eq
    unfold Transport.live
    rw [eq]
    obtain ⟨_,_,le,_,history⟩ := original
    exact (history k le (Nat.le_refl _)).1
  · exact ProcessRun.same_fields fun _ lo hi => h.field (by omega) hi
  · unfold Transport.active
    rw [h.root]
    exact active
  · have area : Inside serviceBytes lm.currentSlotAddr 4 :=
      ⟨by decide,by decide,fun _ lo hi => .inl ⟨lo,hi⟩⟩
    exact (LoaderSpan.word32 h.words _ area.byte).trans current

theorem request_through (req : Transport.request lm art s j k nr)
    (time : k ≤ t) (ring : ∀ u, k ≤ u → u ≤ t → (s u).cpu.CPL = 0)
    (keep : ∀ u, k ≤ u → u < t → ServiceFrame (s u) (s (u+1))) :
    Transport.request lm art s j t nr := by
  induction t with
  | zero =>
    have eq : k = 0 := by omega
    exact eq ▸ req
  | succ t ih =>
    rcases Nat.lt_or_eq_of_le time with earlier | eq
    · have before := ih (by omega) (fun u hu ht => ring u hu (by omega))
        (fun u hu ht => keep u hu (by omega))
      obtain ⟨lt,entered,service,number,hist⟩ := before
      refine ⟨by omega,entered,service,number,?_⟩
      intro u hu ht
      rcases Nat.lt_or_eq_of_le ht with le | rfl
      · exact hist u hu (by omega)
      · exact ⟨ring _ time (Nat.le_refl _),
          (keep t (by omega) (by omega)).next (hist t lt (Nat.le_refl _)).2⟩
    · exact eq ▸ req

def CheckedStores (e : PlatformEnv) (sig : SignalSchedule) (J : Addr → UInt8 → Prop) : Check :=
  fun i x y _ => ServiceFrame x y ∧ Logged J (storesAt e (raiseSignal (sig i) x))

theorem receive_plan
    (req : Transport.request lm art (traceWith e sig b) j k 35)
    (proc : regRdi (traceWith e sig b k).cpu = Transport.proc lm 0)
    (dest : regRsi (traceWith e sig b k).cpu = regRdi (traceWith e sig b j).cpu)
    (len : (regRcx (traceWith e sig b k).cpu).toNat ≤ (regRsi (traceWith e sig b j).cpu).toNat)
    (bound : (regRdx (traceWith e sig b k).cpu).toNat +
      (regRcx (traceWith e sig b k).cpu).toNat ≤ enaRxBufBase + enaRxBufPoolSize)
    (tree : SlotMap.Holds (traceWith e sig b k).cpu.external 0)
    (path : Resume.PrefixPlan e sig (CheckedStores e sig (rxAt (traceWith e sig b k)))
      k (traceWith e sig b k) R)
    (popped : ∀ {i y}, R i y →
      (regRsp (traceWith e sig b k).cpu).toNat < (regRsp y.cpu).toNat) :
    Transport.receiveCopy lm art (traceWith e sig b) k
      (fun i => storesAt e (steppedWith e sig b i)) (CoveredPrefix e sig b) := by
  apply receiveCopy req proc dest len bound tree
  intro u time covered stack
  have start := covered.mono (show k ≤ u+1 by omega)
  have steps : ∃ y, Span e sig (CheckedStores e sig (rxAt (traceWith e sig b k)))
      k (traceWith e sig b k) (u+1) y := by
    apply path.throughUntil (by omega)
    intro i y pre before done
    have le : k ≤ i := pre.fold (fun r _ => k ≤ r) (Nat.le_refl _)
      (fun _ _ _ _ h _ _ => Nat.le.step h)
    have low := (stack i le (by omega)).2
    rw [(pre.traced rfl start).2.1] at low
    exact Nat.not_lt_of_ge low (popped done)
  obtain ⟨_,span⟩ := steps
  have checks := (span.traced rfl start).2.2
  have atU := request_through req time (fun i lo hi => (stack i lo hi).1)
    (fun i lo hi => (checks i lo (by omega)).1)
  have role := (atU.2.2.2.2 u atU.1 (Nat.le_refl _)).2
  exact (checks u time (by omega)).2.mono fun _ _ byte => ⟨role,byte⟩

end Kernel.Proofs.Direct.HighCopy
