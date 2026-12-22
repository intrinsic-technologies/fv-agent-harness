import Kernel.Proofs.PrepCopyCaller
import Kernel.Proofs.PrepCopyBanks

namespace Kernel.Proofs.Direct.PrepCopy
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.GrubBoot
open PrepCert (Read Store Permit)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1600000

variable {w : InitialWorld} {l : Loader} {m : Ram} {x : View} {n : Nat}
  {pc ip ret dst d a : Addr}

theorem Source.read (h : Source a n) (back : Backed m ⟨a,n⟩) : Read m a n := by
  obtain ⟨lo,bound,safe⟩ := h
  refine ⟨bound,⟨by omega,.inr lo⟩,?_,by omega,?_⟩
  · exact fun i hi => back _ (LoaderSpan.member (by omega) hi)
  · intro p hp
    unfold PrepCert.Scratch at hp
    omega

theorem Target.area (h : Target dst d n) (back : Backed m ⟨d,n⟩) :
    (dst = d ∧ Store m d n) ∨ (BusMemory.High dst d n ∧ Backed m ⟨d,n⟩) := by
  cases h with
  | high path _ => exact .inr ⟨path,back⟩
  | low eq lo hi =>
    have src : Source d n := ⟨by omega,by omega,by omega⟩
    refine .inl ⟨eq,src.read back,by omega,?_⟩
    intro p hp
    unfold PrepCert.Protected imm inText inRO BootPT.used at hp
    omega

theorem CallInput.frameArea (h : CallInput pc dst d a n x) : Store x.ram 0x123fee0 16 := by
  have rd : Read x.ram 0x123fee0 16 := by
    refine ⟨by decide,by decide,?_,by decide,?_⟩
    · exact fun i hi => h.stack _ (LoaderSpan.member (by decide) hi)
    · intro p hp
      change p.toNat < 0x123fee0 ∨ 0x123fee0+16 ≤ p.toNat
      unfold PrepCert.Scratch at hp
      omega
  refine ⟨rd,by decide,?_⟩
  intro p hp
  unfold PrepCert.Protected imm inText inRO BootPT.used at hp
  change p.toNat < 0x123fee0 ∨ 0x123fee0+16 ≤ p.toNat
  omega

theorem CallInput.callAddr (h : CallInput pc dst d a n x) : x.sp-8 = 0x123fee8 := by
  exact congrArg (fun sp : Addr => sp-8) h.sp

theorem CallInput.store (h : CallInput pc dst d a n x) : Store x.ram (x.sp-8) 8 := by
  rw [h.callAddr]
  exact storePart h.frameArea (fun _ hp => hp) 8 8 (by decide) (by decide)

theorem CallInput.permit (h : CallInput pc dst d a n x) (ret : Addr) :
    Permit w l (.store (x.sp-8) ret) := by
  rw [h.callAddr]
  intro p lo hi
  change 0x123fee8 ≤ p.toNat at lo
  change p.toNat < 0x123fee8 + 8 at hi
  exact .inl (declared_stack w p (by unfold Window; omega))

theorem CallInput.caller (h : CallInput pc dst d a n x) (src : Source a n)
    (t : Target dst d n) (inside : inText ret) :
    Caller w 0x123fee0 ret dst d a n (pushed x ip ret) := by
  have pres (p : Addr) (hp : (peek x.ram p).isSome) :
      (peek (pushed x ip ret).ram p).isSome :=
    memStore_isSome x.ram 0x123fee8 ret p hp
  have transfer (p : PhysRange) (back : Backed x.ram p) : Backed (pushed x ip ret).ram p :=
    fun b hb => pres b (back b hb)
  refine ⟨?_,?_,?_,?_,by decide,?_,inside,?_,fun _ => src.read (transfer _ h.source),
    fun _ => t.area (transfer _ h.dest),t.declared w,?_,fun _ => t.stack⟩
  · simp [pushed,View.put]
  · simpa [pushed,View.put] using h.arg
  · simpa [pushed,View.put] using h.src
  · simpa [pushed,View.put] using h.len
  · exact storePart h.frameArea pres 0 16 (by decide) (by decide)
  · exact word64_at x.ram 0x123fee8 ret
  · intro _
    obtain ⟨bound,fit,apart⟩ := src.stack
    exact ⟨by decide,fit,by omega⟩

end Kernel.Proofs.Direct.PrepCopy
