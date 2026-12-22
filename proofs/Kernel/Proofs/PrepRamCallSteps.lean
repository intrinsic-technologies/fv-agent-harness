import Kernel.Proofs.PrepRamArguments
import Kernel.Proofs.FxStateDecode
import Kernel.Proofs.PrepRamMultiboot

namespace Kernel.Proofs.Direct.PrepRam.Call
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.World Kernel.Spec.Platform
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.GrubBoot
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 800000

theorem magic_bytes : Encoded 0x20033a (Form.load32 7 (.rip 0xcec8)).bytes :=
  by decide +kernel

theorem info_bytes : Encoded 0x200340 (Form.load32 6 (.rip 0xcec6)).bytes :=
  by decide +kernel

theorem call_bytes : Encoded 0x200346 (Form.call 0xa185).bytes :=
  by decide +kernel

def returned (x : View) : View :=
  ⟨0x20033a,x.put 4 0x1240000,x.flags,x.ram⟩

def first (x : View) : View :=
  ⟨0x200340,(returned x).put 7 0x2badb002,x.flags,x.ram⟩

def second (l : Loader) (x : View) : View :=
  ⟨0x200346,(first x).put 6 l.info,x.flags,x.ram⟩

variable {x : View} {l : Loader} {w : InitialWorld} {e : PlatformEnv}

theorem pop (sp : x.regs[4] = 0x123fff8) (ret : WordAt x.ram 0x123fff8 0x20033a)
    (sample : Sample) : (Form.ret.eval x sample).apply x = returned x := by
  change View.mk (memLoad x.ram x.regs[4] 64) (x.put 4 (x.regs[4]+8)) x.flags x.ram = _
  rw [sp,ret.read]
  rfl

theorem magic (tags : Tags l x.ram) (sample : Sample) :
    ((Form.load32 7 (.rip 0xcec8)).eval (returned x) sample).apply (returned x) = first x := by
  change View.mk 0x200340 ((returned x).put 7 ((memLoad x.ram 0x20d208 32).setWidth 64))
    x.flags x.ram = _
  rw [tags.magic.ram (by decide)]
  rfl

theorem info (tags : Tags l x.ram) (h : l.Valid w e x.ram) (sample : Sample) :
    ((Form.load32 6 (.rip 0xcec6)).eval (first x) sample).apply (first x) = second l x := by
  change View.mk 0x200346 ((first x).put 6 ((memLoad x.ram 0x20d20c 32).setWidth 64))
    x.flags x.ram = _
  rw [tags.readInfo h]
  rfl

theorem push_address (l : Loader) (x : View) : (second l x).sp - 8 = 0x123fff8 := by
  direct_regs [second,first,returned]

theorem finish (l : Loader) (x : View) (sample : Sample) :
    CallPost l x.ram (((Form.call 0xa185).eval (second l x) sample).apply (second l x)) := by
  apply CallPost.push
  · rfl
  · direct_regs [Form.call,second,first,returned]
  · direct_regs [Form.call,second,first,returned]
  · direct_regs [Form.call,second,first,returned]
  · change memStore x.ram ((second l x).sp - 8) (0x20034b#64) = _
    rw [push_address]

end Kernel.Proofs.Direct.PrepRam.Call
