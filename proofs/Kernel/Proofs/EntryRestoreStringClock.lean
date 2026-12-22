import Kernel.Proofs.LoaderBoundaryDirectionReport
import Kernel.Proofs.NanoTimeGuard

namespace Kernel.Proofs.Direct.LoaderBoundary.Direction
open X86.Machine X86Proofs Kernel.Spec Registry
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

namespace Checked.NanoTime

def Invocation (pc ret : Addr) : Prop :=
  ∃ d : BitVec 32, PC.Site (Marked Direct.Site) pc (Form.call d) ∧
    pc+5+d.signExtend 64 = 0x206d60 ∧ pc+5 = ret ∧ ret.toNat < 2^30

theorem invocation {pc ret : Addr} (site : Direct.NanoTime.Invocation pc ret)
    (ok : (pc == 0x202310) = false) : Invocation pc ret := by
  obtain ⟨d,call,tgt,back,lo⟩ := site
  exact ⟨d,stamp _ _ _ call ok (fun _ _ => rfl),tgt,back,lo⟩

theorem site208d04 : Invocation 0x208d04 0x208d09 := invocation Direct.NanoTime.site208d04 rfl
theorem site208d1e : Invocation 0x208d1e 0x208d23 := invocation Direct.NanoTime.site208d1e rfl
theorem site209c4a : Invocation 0x209c4a 0x209c4f := invocation Direct.NanoTime.site209c4a rfl
theorem site209c96 : Invocation 0x209c96 0x209c9b := invocation Direct.NanoTime.site209c96 rfl
theorem site209cad : Invocation 0x209cad 0x209cb2 := invocation Direct.NanoTime.site209cad rfl

structure Conversion (p : Addr) (a b : BitVec 32) : Prop where
  sub : PC.Site (Marked Direct.Site) p (Form.subLoad64 0x48 0 (.rip a))
  subTarget : p+7+a.signExtend 64 = 0x629968
  load : PC.Site (Marked Direct.Site) (p+7) (Form.load64 0x48 1 (.rip b))
  loadTarget : p+7+7+b.signExtend 64 = 0x20d200
  clear₁ : PC.Site (Marked Direct.Site) (p+14) (Form.xor32 0xd2)
  div₁ : PC.Site (Marked Direct.Site) (p+16) (Form.div64 0x48 0xf1)
  mul₁ : PC.Site (Marked Direct.Site) (p+19) (Form.imul64Imm32 0x48 0xf0 1000)
  mul₂ : PC.Site (Marked Direct.Site) (p+26) (Form.imul64Imm32 0x48 0xc2 1000)
  clear₂ : PC.Site (Marked Direct.Site) (p+33) (Form.xor32 0xd2)
  div₂ : PC.Site (Marked Direct.Site) (p+35) (Form.div64 0x48 0xf1)

theorem standalone : Conversion 0x206d69 0x422bf8 0x6489 := by
  have h := Direct.NanoTime.standalone
  refine ⟨stamp _ _ _ h.sub rfl ?_,h.subTarget,stamp _ _ _ h.load rfl (fun _ _ => rfl),
    h.loadTarget,stamp _ _ _ h.clear₁ rfl ?_,stamp _ _ _ h.div₁ rfl ?_,
    stamp _ _ _ h.mul₁ rfl ?_,stamp _ _ _ h.mul₂ rfl ?_,
    stamp _ _ _ h.clear₂ rfl ?_,stamp _ _ _ h.div₂ rfl ?_⟩
  all_goals intro x s; exact dfBit_store _ x.flags

end Checked.NanoTime

boundary_direction NicExec.GuardCert.atPc
boundary_direction NicExec.GuardCert.call
boundary_direction NanoTime.guarded
end Kernel.Proofs.Direct.LoaderBoundary.Direction
