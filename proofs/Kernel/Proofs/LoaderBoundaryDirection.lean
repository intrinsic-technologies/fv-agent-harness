import Kernel.Proofs.LoaderBoundaryCert
import Kernel.Proofs.RegistryPC

namespace Kernel.Proofs.Direct.LoaderBoundary.Direction
open X86 X86.Machine X86Proofs Kernel.Spec Registry
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 300000

def Preserves (op : Form) : Prop :=
  ∀ x s, dfBit (op.eval x s).flags = dfBit x.flags

def Marked (S : Addr → Form → Prop) (pc : Addr) (op : Form) : Prop :=
  S pc op ∧ Preserves op

theorem stamp (S : Addr → Form → Prop) (pc : Addr) (op : Form)
    (site : S pc op) (ok : (pc == 0x202310) = false) (df : Preserves op) :
    PC.Site (Marked S) pc op :=
  PC.stamp _ pc op ⟨site,df⟩ ok

theorem mark (S : Addr → Form → Prop) (pc : Addr) (op : Form)
    (site : PC.Site S pc op) (df : Preserves op) : PC.Site (Marked S) pc op :=
  ⟨⟨site.original,df⟩,site.skip⟩

theorem Checked.LoaderBoundary.Site.ofDirect {op : Form} {pc : Addr}
    (site : PC.Site (Marked Direct.Site) pc op) :
    PC.Site (Marked LoaderBoundary.Site) pc op :=
  ⟨⟨_root_.Kernel.Proofs.Direct.LoaderBoundary.Site.ofDirect site.original.1,site.original.2⟩,site.skip⟩

variable {S : Addr → Form → Prop} {n : Nat} {x : View} {Q : View → Prop}

theorem Checked.LoaderBoundary.Cert.ofDirect {x : View} {Q : View → Prop} {n : Nat}
    (h : PC.Cert (Marked Direct.Site) n x Q) : PC.Cert (Marked Direct.LoaderBoundary.Site) n x Q := by
  induction h with
  | done p => exact .done p
  | issue site ip guard _ ih =>
    exact .issue (Checked.LoaderBoundary.Site.ofDirect site) ip guard ih

end Kernel.Proofs.Direct.LoaderBoundary.Direction
