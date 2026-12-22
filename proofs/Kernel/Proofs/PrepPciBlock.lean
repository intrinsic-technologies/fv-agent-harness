import Kernel.Proofs.PrepPciInterrupt
import Kernel.Proofs.PrepCertRun

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.PrepPci
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.GrubBoot

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1000000

variable {g : Setup} {x : View} {p : Pci} {s t : GrubBoot.State}
variable {Q : Post} {n : Nat} {R : View → Prop}

theorem Cursor.retained (h : Cursor g x p s) :
    PrepCert.Retained g.w g.l g.m g.e g.h (PrepJoin.initialized c6iMetalLayout) s s :=
  ⟨h.ready.boundary,h.ready.ctx,h.ready.safe,h.ready.fixed.eq,h.ready.fixed.vector,
    rfl,fun _ _ => rfl,rfl,rfl,fun _ hp => hp⟩

theorem Cursor.arrived (h : Cursor g x p s)
    (out : PrepCert.Arrived g.w g.l g.m g.e g.h (PrepJoin.initialized c6iMetalLayout) s R t) :
    ∃ y, R y ∧ Cursor g y p t := by
  obtain ⟨y,post,matchView⟩ := out.out
  exact ⟨y,post,⟨⟨out.safe,out.context,out.fixed,
    fun i hi => (out.upper i hi).trans (h.ready.upper i hi),out.backed h.ready.back⟩,
    out.boundary,out.df.trans h.ready.df,out.flags.trans h.ready.flags⟩,matchView,
    out.pci.trans h.pci⟩

theorem Block.cert (cert : PrepCert.Cert g.w g.l n x R)
    (cont : ∀ {y}, R y → Block g y p Q) : Block g x p Q := by
  intro s start
  have handle : PrepCert.Handle g.w g.l g.m g.e g.h :=
    fun hb hs ctx active a b pending => PrepNmi.roundtrip g.env hb hs ctx active a b pending
  apply (cert.run handle rfl rfl start.retained start.matchView).bind
  intro t out
  obtain ⟨y,post,cur⟩ := start.arrived out
  exact cont post cur

theorem Block.exactView {y : View} (cert : PrepCert.Cert g.w g.l n x (fun z => z = y))
    (cont : Block g y p Q) : Block g x p Q :=
  Block.cert cert fun eq => eq.symm ▸ cont

end Kernel.Proofs.Direct.PrepPci
