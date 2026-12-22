import Kernel.Proofs.EntryRestoreStringClock
import Kernel.Proofs.NicBarEarlyRule

open X86.Machine X86Proofs Kernel.Spec
open Kernel.Proofs.Direct (Form)
open Kernel.Proofs.Direct.LoaderBoundary.Direction (Marked)
namespace Kernel.Proofs.Direct.NetRun.Early.Local.Kernel.Proofs.Direct.LoaderBoundary.Direction.Checked.NanoTime
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000

def Invocation (pc ret : Addr) : Prop :=
  ∃ d : BitVec 32, _root_.Kernel.Proofs.Direct.NetRun.Early.Site (Marked _root_.Kernel.Proofs.Direct.Site) pc (Form.call d) ∧
    pc+5+d.signExtend 64 = 0x206d60 ∧ pc+5 = ret ∧ ret.toNat < 2^30

theorem invocation {pc ret : Addr}
    (old : _root_.Kernel.Proofs.Direct.LoaderBoundary.Direction.Checked.NanoTime.Invocation pc ret)
    (other : pc ≠ KernelLinkMap.pinned.rxCopyEntryPc) : Invocation pc ret := by
  obtain ⟨d,call,tgt,back,lo⟩ := old
  exact ⟨d,⟨call.original,call.skip,other⟩,tgt,back,lo⟩

theorem site208d04 : Invocation 0x208d04 0x208d09 :=
  invocation _root_.Kernel.Proofs.Direct.LoaderBoundary.Direction.Checked.NanoTime.site208d04 (by decide)

theorem site208d1e : Invocation 0x208d1e 0x208d23 :=
  invocation _root_.Kernel.Proofs.Direct.LoaderBoundary.Direction.Checked.NanoTime.site208d1e (by decide)

theorem site209c4a : Invocation 0x209c4a 0x209c4f :=
  invocation _root_.Kernel.Proofs.Direct.LoaderBoundary.Direction.Checked.NanoTime.site209c4a (by decide)

theorem site209c96 : Invocation 0x209c96 0x209c9b :=
  invocation _root_.Kernel.Proofs.Direct.LoaderBoundary.Direction.Checked.NanoTime.site209c96 (by decide)

theorem site209cad : Invocation 0x209cad 0x209cb2 :=
  invocation _root_.Kernel.Proofs.Direct.LoaderBoundary.Direction.Checked.NanoTime.site209cad (by decide)

structure Conversion (p : Addr) (a b : BitVec 32) : Prop where
  sub : _root_.Kernel.Proofs.Direct.NetRun.Early.Site (Marked _root_.Kernel.Proofs.Direct.Site) p (Form.subLoad64 0x48 0 (.rip a))
  subTarget : p+7+a.signExtend 64 = 0x629968
  load : _root_.Kernel.Proofs.Direct.NetRun.Early.Site (Marked _root_.Kernel.Proofs.Direct.Site) (p+7) (Form.load64 0x48 1 (.rip b))
  loadTarget : p+7+7+b.signExtend 64 = 0x20d200
  clear₁ : _root_.Kernel.Proofs.Direct.NetRun.Early.Site (Marked _root_.Kernel.Proofs.Direct.Site) (p+14) (Form.xor32 0xd2)
  div₁ : _root_.Kernel.Proofs.Direct.NetRun.Early.Site (Marked _root_.Kernel.Proofs.Direct.Site) (p+16) (Form.div64 0x48 0xf1)
  mul₁ : _root_.Kernel.Proofs.Direct.NetRun.Early.Site (Marked _root_.Kernel.Proofs.Direct.Site) (p+19) (Form.imul64Imm32 0x48 0xf0 1000)
  mul₂ : _root_.Kernel.Proofs.Direct.NetRun.Early.Site (Marked _root_.Kernel.Proofs.Direct.Site) (p+26) (Form.imul64Imm32 0x48 0xc2 1000)
  clear₂ : _root_.Kernel.Proofs.Direct.NetRun.Early.Site (Marked _root_.Kernel.Proofs.Direct.Site) (p+33) (Form.xor32 0xd2)
  div₂ : _root_.Kernel.Proofs.Direct.NetRun.Early.Site (Marked _root_.Kernel.Proofs.Direct.Site) (p+35) (Form.div64 0x48 0xf1)

theorem standalone : Conversion 0x206d69 0x422bf8 0x6489 := by
  have h := _root_.Kernel.Proofs.Direct.LoaderBoundary.Direction.Checked.NanoTime.standalone
  exact ⟨⟨h.sub.original,h.sub.skip,by decide⟩,h.subTarget,
    ⟨h.load.original,h.load.skip,by decide⟩,h.loadTarget,
    ⟨h.clear₁.original,h.clear₁.skip,by decide⟩,⟨h.div₁.original,h.div₁.skip,by decide⟩,
    ⟨h.mul₁.original,h.mul₁.skip,by decide⟩,⟨h.mul₂.original,h.mul₂.skip,by decide⟩,
    ⟨h.clear₂.original,h.clear₂.skip,by decide⟩,⟨h.div₂.original,h.div₂.skip,by decide⟩⟩

end Kernel.Proofs.Direct.NetRun.Early.Local.Kernel.Proofs.Direct.LoaderBoundary.Direction.Checked.NanoTime
