import Kernel.Proofs.HighCopyStaged
import Kernel.Proofs.LoaderSpanEntry
import Kernel.Proofs.DmaRun
import Kernel.Proofs.HighCert

namespace Kernel.Proofs.Direct.HighCopy.Staged
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.PageTable
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 800000

variable {m r : Ram} {slot : Fin 16} {va d : Addr} {n : Nat}
variable {e : PlatformEnv} {b : PlatformState} {t : BusCpu} {w : InitialWorld}

theorem bytes (h : Staged m r slot va d n) :
    ∃ f : ByteArray, f.size = n ∧ ∀ i : Fin f.size, peek r (d + bump i.val) = some f[i.val] := by
  let f := ramReadBytes r d n
  have size : f.size = n := LoaderSpan.read_size r d n
  have read : ramReadBytes r d f.size = f := by rw [size]
  refine ⟨f,size,?_⟩
  intro i
  have got := LoaderSpan.read_get read i.val i.isLt
  change (peek r (d + bump i.val)).getD 0 = f[i.val] at got
  obtain ⟨v,seen,_⟩ := h i.val (by have := i.isLt; omega)
  rw [seen] at got ⊢
  exact congrArg some got

theorem mapped (h : Staged m r slot va d n) {f : ByteArray} (size : f.size = n)
    (data : ∀ i : Fin f.size, peek r (d + bump i.val) = some f[i.val]) :
    ∀ i : Fin f.size, userMappedByte m (va.toNat+i.val) f[i.val] slot := by
  intro i
  obtain ⟨v,seen,src⟩ := h i.val (by have := i.isLt; omega)
  have eq := Option.some.inj (seen.symm.trans (data i))
  exact eq ▸ src

theorem matched {x y : View} (h : Staged m x.ram slot va d n)
    (lo : enaTxBufBase ≤ d.toNat) (hi : d.toNat+n ≤ enaTxBufBase + enaTxBufPoolSize)
    (same : HighCert.Matches (Window d.toNat n) x y) : Staged m y.ram slot va d n := by
  refine h.frame (Nat.le_trans hi (by decide)) (same.mem.mono ?_)
  intro p hp
  have dma : HighCert.Dma p := by
    change 0x1620000 ≤ d.toNat at lo
    change d.toNat+n ≤ 0x1630000 at hi
    unfold Window at hp
    unfold HighCert.Dma
    omega
  exact .inl ⟨.inr (.inr (.inl dma)),fun _ => hp⟩

variable [Kernel.Proofs.NetworkConfig]

theorem after {sig : SignalSchedule} {k : Nat}
    (h : Staged m t.external.ram slot va d n)
    (lo : enaTxBufBase ≤ d.toNat) (hi : d.toNat+n ≤ enaTxBufBase + enaTxBufPoolSize)
    (boot : Booted pin w e b) (cpu : BusStep e (steppedWith e sig b k) t)
    (targets : let a := steppedWith e sig b k
               DmaRun.ServiceTargets a.nic.cfg a.nic.dev t.external.ram (e.nicInput a.stepNum)) :
    Staged m (traceWith e sig b (k+1)).cpu.external slot va d n := by
  refine h.frame (Nat.le_trans hi (by decide)) ((DmaRun.inputs_after boot cpu targets).mono ?_)
  intro p hp
  change 0x1620000 ≤ d.toNat at lo
  change d.toNat+n ≤ 0x1630000 at hi
  unfold Window at hp
  exact .inr (.inr (.inr ⟨by omega,by omega⟩))

end Kernel.Proofs.Direct.HighCopy.Staged
