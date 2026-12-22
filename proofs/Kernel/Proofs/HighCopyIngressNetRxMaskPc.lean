import Kernel.Proofs.HighCopyIngressNetRxFilterTick
import Kernel.Proofs.IngressRunMaskState

namespace Kernel.Proofs.Direct.SlotModel.NetRow
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution Kernel.Proofs.Checked.Ena
open Kernel.Proofs.Direct.IngressFilter (callPCs validPCs shortPCs guardPCs verdictPCs finishPCs
  seedPCs tcpLoopPCs tcpFoldPCs roundPCs tailPCs oddPCs)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 800000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b start a c : PlatformState} {j h i : Nat} {o : StepObs}
  {pkt : RxCompletion} {live : List RxCompletion} {f : ByteArray}

abbrev LowPC (q : Addr) : Prop := q.toNat < 0x209000

def lowB (q : Addr) : Bool := decide (q.toNat < 0x209000)

theorem ofAll {xs : List Addr} (h : xs.all lowB = true) : ∀ q ∈ xs, LowPC q :=
  fun q hq => of_decide_eq_true (List.all_eq_true.mp h q hq)

theorem lowAppend {xs ys : List Addr} (h1 : ∀ q ∈ xs, LowPC q) (h2 : ∀ q ∈ ys, LowPC q) :
    ∀ q ∈ xs ++ ys, LowPC q := by
  intro q hq
  rcases List.mem_append.mp hq with a | a
  · exact h1 q a
  · exact h2 q a

theorem ipLoopLow : ∀ k, ∀ q ∈ IngressFilter.ipLoopPCs k, LowPC q
  | 0 => by simp [IngressFilter.ipLoopPCs]
  | k+1 => by
    simp only [IngressFilter.ipLoopPCs]
    exact lowAppend (ofAll (xs := IngressFilter.ipRoundPCs) rfl) (ipLoopLow k)

theorem seedLow : ∀ q ∈ seedPCs, LowPC q := by
  unfold seedPCs IngressFilter.checkPCs IngressFilter.ipSumPCs
  refine lowAppend (lowAppend (ofAll (xs := IngressFilter.headerPCs) rfl)
    (lowAppend (ofAll (xs := IngressFilter.lengthPCs) rfl)
      (ofAll (xs := IngressFilter.offsetPCs) rfl)))
    (lowAppend (lowAppend (ofAll (xs := ([0x207699,0x20769c] : List Addr)) rfl) (ipLoopLow 10))
      (lowAppend (ofAll (xs := IngressFilter.ipFoldPCs) rfl)
        (ofAll (xs := IngressFilter.pseudoPCs) rfl)))

theorem tcpLoopLow : ∀ k, ∀ q ∈ tcpLoopPCs k, LowPC q
  | 0 => by
    simp only [tcpLoopPCs]
    exact ofAll (xs := tailPCs) rfl
  | 1 => by
    simp only [tcpLoopPCs]
    exact lowAppend (ofAll (xs := tailPCs) rfl) (ofAll (xs := oddPCs) rfl)
  | k+2 => by
    simp only [tcpLoopPCs]
    refine lowAppend ?_ (tcpLoopLow k)
    unfold roundPCs
    exact lowAppend (ofAll (xs := ([0x207737,0x20773a] : List Addr)) rfl)
      (lowAppend (lowAppend (ofAll (xs := IngressFilter.highPCs) rfl)
        (ofAll (xs := IngressFilter.lowPCs) rfl))
        (ofAll (xs := ([0x207770,0x207774] : List Addr)) rfl))

theorem callLow (n : Nat) : ∀ q ∈ callPCs n, LowPC q := by
  unfold callPCs
  split
  · unfold validPCs verdictPCs
    exact lowAppend (ofAll (xs := guardPCs) rfl)
      (lowAppend (lowAppend seedLow
        (lowAppend (ofAll (xs := ([0x20772a,0x20772e,0x207734] : List Addr)) rfl)
          (lowAppend (tcpLoopLow _) (ofAll (xs := tcpFoldPCs) rfl))))
        (ofAll (xs := finishPCs) rfl))
  · unfold shortPCs
    exact lowAppend (ofAll (xs := guardPCs) rfl) (ofAll (xs := ([0x2077d3,0x2077d5] : List Addr)) rfl)

theorem notMaskLow {x y : PlatformState} (low : LowPC x.cpu.RIP) : ¬ RunIngress.MaskPC x y := by
  unfold LowPC at low
  intro m
  cases m with
  | start r _ _ => rw [r] at low; exact absurd low (by decide)
  | test r _ => rw [r] at low; exact absurd low (by decide)
  | branch r _ _ => rw [r] at low; exact absurd low (by decide)
  | discard r _ => rw [r] at low; exact absurd low (by decide)

variable [Kernel.Proofs.NetworkConfig]

theorem RxFilterCursor.low {ps : List Addr} {pc : Addr}
    (cur : RxFilterCursor w e sig b j start h pkt live f (pc :: ps) i a) : LowPC a.cpu.RIP := by
  obtain ⟨v,code,_,mt,_⟩ := cur.run.suffix
  obtain ⟨_,_,_,_,ip,_⟩ := code.uncons w
  obtain ⟨pre,eq⟩ := cur.suffix
  have mem : pc ∈ callPCs f.size := by rw [eq]; simp
  have rip : a.cpu.RIP = pc := mt.pc.trans ip
  rw [rip]
  exact callLow _ pc mem

theorem RxFilterTick.notMask (tick : RxFilterTick w e sig b j start h pkt live f i a c o)
    (y : PlatformState) : ¬ RunIngress.MaskPC a y := by
  cases tick with
  | issue cur _ _ => exact notMaskLow cur.low
  | enter cur _ _ => exact notMaskLow cur.low
  | leave _ p _ =>
    apply notMaskLow
    unfold LowPC
    rw [p.trip.delivery.rip]
    decide

end Kernel.Proofs.Direct.SlotModel.NetRow
