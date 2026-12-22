import Harness.Proofs.Virtual.Translate
import Harness.Proofs.Window.Software

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 850000
namespace JobChannel.Startup.Virtual
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open Harness.Proofs.KernelSupport.Paging Harness.Proofs.KernelSupport.LifterPaging Kernel.Spec.Layout
open JobChannel.Startup.RingThree JobChannel.Startup.Window
open X86.Machine.Bindings.PhysicalAccess
variable {a : Home} {live : Present}

variable {m m' : Ram} {n : Nat} {v : Address}

theorem sparse_preserved (im : Sparse a live m) (sp : Span live v.toNat (n/8))
    (x : BitVec n) :
    Sparse a live (memStore (virtual a live m) v x).ram := by
  rw [same_write a m sp x]
  have w : Within a v.toNat (n/8) m (memStore m (Window.base a v.toNat) x) :=
    memStore_getElem?_of_ne m (Window.base a v.toNat) x
  exact im.preserved (w.tables sp)

variable [b : Bindings] {s t : Cpu a live}

structure Ok (s : Cpu a live) : Prop where
  window : Window.Ready a live (hardware s)
  fetchOk : FetchConditions (view a live) (hardware s)
  lam : Prelude.ReportsCPUFeature b.processor s CPUID_LAM_Encoding false
  lass : Prelude.ReportsCPUFeature b.processor s CPUID_LASS_Encoding false
  segments : ∀ x : Bool, (if x then s.SS else s.DS).is_code.isSome ∧
    (if x then s.SS else s.DS).is_64bit_mode_data_segment.isSome
  stack : s.SS.is_stack = some true
  rpl : Runtime.Unsigned (Segment_Selector.RPL s.CS.selector) = 3
  holes : Sparse a live s.external.ram

theorem Ok.fixed (h : Ok s) (f : fixedPart t = fixedPart s)
    (all : Sparse a live t.external.ram) : Ok t := by
  have im := all.toImage
  have cs : t.CS = s.CS := congrArg (·.CS) f
  have ss : t.SS = s.SS := congrArg (·.SS) f
  have ds : t.DS = s.DS := congrArg (·.DS) f
  have hw : fixedPart (hardware t) = fixedPart (hardware s) := f
  let r : UserReady (view a live) (hardware s) :=
    ⟨h.window.ctl,h.window.image.backed h.window.cap⟩
  refine ⟨⟨im,h.window.cap,(r.of_fixedPart hw (im.backed h.window.cap)).toControls,?_⟩,
    h.fetchOk.of_fixedPart hw,reportsCPUFeature_of_sameControls (SameControls.of_fixedPart f) h.lam,
    reportsCPUFeature_of_sameControls (SameControls.of_fixedPart f) h.lass,?_,ss ▸ h.stack,cs ▸ h.rpl,all⟩
  · intro va pa valid
    exact (getMemoryType_readOnly pa 0).run_of_related (SameControls.of_fixedPart hw)
      (congrArg Prod.fst (h.window.wb va pa valid))
  · rw [ss,ds]
    exact h.segments

theorem Ok.other (h : Ok s) (f : fixedPart t = fixedPart s) (eq : t.external = s.external) :
    Ok t := h.fixed f (eq ▸ h.holes)

theorem Ok.store (h : Ok s) (f : fixedPart t = fixedPart s) (x : BitVec n)
    (eq : t.external = memStore s.external v x) (sp : Span live v.toNat (n/8)) : Ok t := by
  apply h.fixed f
  rw [eq]
  exact sparse_preserved h.holes sp x

end JobChannel.Startup.Virtual
