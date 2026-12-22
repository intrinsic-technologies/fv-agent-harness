import Harness.Proofs.CopyFlow
import Harness.Spec.Agent.Confinement

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 8192
set_option backward.isDefEq.lazyWhnfCore true
namespace JobChannel.HTTPS.Agent.Low
open X86 X86.Machine Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Harness.Spec.Runtime Kernel.Spec.Guarantees Kernel.Spec.Statement
open Kernel.Spec.Guarantees.Definitions Kernel.Spec.Execution
open Device
variable {r : KernelRun} {k l u : Nat} {x : Word}

theorem ScheduledKernel.masked (o : ScheduledKernel r) (cov : r.Covered k) :
    interruptFlag (r.state k).cpu = 0#1 :=
  o.booted.confinement.confinement.interruptsClear _ _ _ _ r.boot k cov

theorem ScheduledKernel.progress (o : ScheduledKernel r) (finite : FiniteNmiBursts r) :
    (∃ j, r.Covered j ∧ (r.state j).cpu.CPL = 3 ∧
      large.layout.activeSlotOfCR3 (r.state j).cpu.CR3 = some 0) ∧
    ((∀ j, r.Covered j) → ∀ i : Nat,
      (∃ j ≥ i, (r.state j).cpu.CPL = 3 ∧
        (large.layout.activeSlotOfCR3 (r.state j).cpu.CR3).isSome) ∨
      (∀ horizon : Nat, ∃ j > horizon, (r.state j).cpu.CPL = 0 ∧
        (r.state j).cpu.RIP = large.idlePollRip)) :=
  o.booted.ingress.robustness.interrupts.finiteNmiProgress _ _ _ _ r.boot finite

theorem covered_kernel (cov : r.Covered k) (ring : (r.state k).cpu.CPL = 0) :
    r.Covered (k+1) := by
  refine covered_succ_iff.mpr ⟨cov,fun gap => ?_⟩
  have bad : (0 : Int) = 3 := ring.symm.trans (gap_at_user gap)
  contradiction

theorem ScheduledKernel.retire (o : ScheduledKernel r) (cov : r.Covered k)
    (ring : (r.state k).cpu.CPL = 0) :
    Platform.step r.env (before r k) = .next (r.state (k+1)) (r.obs k) :=
  Device.scheduled o.booted r k (covered_kernel cov ring)

theorem ist2_iff : Ist2Frame x ↔ NmiFrameBytes awsInterruptProfile x := Iff.rfl

theorem outside_ist2 (low : x.toNat < 0x1200000) : ¬ Ist2Frame x :=
  fun h => by have := h.1; omega

theorem stack_outside_ist2 (stack : 0x1210000 ≤ x.toNat) : ¬ Ist2Frame x :=
  fun h => by have := h.2; omega

theorem protected_not_dma (r : KernelRun) (prot : Direct.Protected x) :
    ¬ NicAsyncDmaMemory large r.world x :=
  fun dma => prot.excluded (mac := r.world.deviceMac) (.inl dma)

theorem ScheduledKernel.nmiPair (o : ScheduledKernel r) (cov : r.Covered (k+1))
    (del : Delivered r k) : NmiPair r k := by
  obtain ⟨more,q,u,n,stores,sp,pc,frame,⟨empty,q',u',n'⟩,clear,resume,ram⟩ :=
    nmiReturns_at_two rfl o.booted.ingress.robustness.interrupts.nmiReturns r.boot cov del
  exact ⟨del,more,q,u,n,stores,sp,pc,frame,empty,q',u',n',clear,resume,ram⟩

theorem NmiPair.ram (h : NmiPair r k) (x : Word) (prot : Direct.Protected x)
    (off : ¬ Ist2Frame x) :
    (r.state (k+2)).cpu.external[x]? = (r.state k).cpu.external[x]? :=
  h.outside x off (protected_not_dma r prot)

theorem NmiPair.store_in_frame (h : NmiPair r k) (x : Word) (v : UInt8)
    (store : (x,v) ∈ storesAt r.env (before r k)) : Ist2Frame x :=
  perm_nmiFrameAddresses_subset (prof := awsInterruptProfile) (by decide) (by decide)
    h.stores x v store

theorem NmiBurst.order (h : NmiBurst r k l) : k ≤ l := by
  induction h with
  | nil => exact Nat.le_refl _
  | cons _ _ ih => omega

theorem NmiBurst.covered (h : NmiBurst r k l) (cov : r.Covered k) : r.Covered l := by
  induction h with
  | nil => exact cov
  | cons pair _ ih => exact ih pair.covered

theorem NmiBurst.ram (h : NmiBurst r k l) (x : Word) (prot : Direct.Protected x)
    (off : ¬ Ist2Frame x) : (r.state l).cpu.external[x]? = (r.state k).cpu.external[x]? := by
  induction h with
  | nil => rfl
  | cons pair _ ih => exact ih.trans (pair.ram x prot off)

theorem resumes_trans {s t u : RamState} (a : ResumesAs s t) (b : ResumesAs t u) :
    ResumesAs s u := by
  rcases a with ⟨a1,a2,a3,a4,⟨a5,a6,a7,a8,a9,a10,a11,a12,a13,a14,a15,a16⟩,
    a17,a18,a19,a20,a21,a22,a23,a24,a25,a26,a27,a28,a29,a30,a31,a32,a33,a34,a35⟩
  rcases b with ⟨b1,b2,b3,b4,⟨b5,b6,b7,b8,b9,b10,b11,b12,b13,b14,b15,b16⟩,
    b17,b18,b19,b20,b21,b22,b23,b24,b25,b26,b27,b28,b29,b30,b31,b32,b33,b34,b35⟩
  exact ⟨b1.trans a1,b2.trans a2,b3.trans a3,b4.trans a4,
    ⟨b5.trans a5,b6.trans a6,b7.trans a7,b8.trans a8,b9.trans a9,b10.trans a10,
      b11.trans a11,b12.trans a12,b13.trans a13,b14.trans a14,b15.trans a15,b16.trans a16⟩,
    b17.trans a17,b18.trans a18,b19.trans a19,b20.trans a20,b21.trans a21,b22.trans a22,
    b23.trans a23,b24.trans a24,b25.trans a25,b26.trans a26,b27.trans a27,b28.trans a28,
    b29.trans a29,b30.trans a30,b31.trans a31,b32.trans a32,b33.trans a33,b34.trans a34,
    b35.trans a35⟩

theorem NmiBurst.resumes (h : NmiBurst r k l) : ResumesAs (r.state k).cpu (r.state l).cpu := by
  induction h with
  | nil => simp only [ResumesAs,VectorFpRegsEq,SystemRegistersEq,and_self]
  | cons pair _ ih => exact resumes_trans pair.resume ih

end JobChannel.HTTPS.Agent.Low
