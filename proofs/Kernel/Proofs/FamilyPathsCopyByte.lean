import Kernel.Proofs.FamilyPathsCopyTame
import Kernel.Proofs.SysTransitionFillTame

namespace Kernel.Proofs.Direct.SlotModel.StackCopy.UserCopy.Str
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Proofs.Direct.UserCopy.Str (Live ByteAt Stored test_byte test_result)
open scoped X86.Runtime.Syntax X86.Machine.Hardware
open scoped Kernel.Proofs.Direct.SlotModel.FillSyntax
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 800000

variable {C : Prop} {K D : Addr → Prop} {J : Addr → UInt8 → Prop}
  {i : Fin 16} {s k p : Addr} {x y : View} {v : BitVec 8}

theorem readTame (a : Live i s k x y) (pc : y.pc = 0x205dfc) (pa : y.regs[0] = p)
    (inside : (c6iMetalLayout.slotRange i).contains p)
    (back : UserRun.SlotBacked y.ram i)
    (priv : C → ¬ Kernel.Spec.PageTable.privatePage.contains p)
    (kfree : ∀ q, K q → ¬ KStack q) :
    HighCert.ATrackT C K D J 9 y (ByteAt i s k p x y) := by
  have lo : (c6iMetalLayout.slotBase i).toNat ≤ p.toNat := inside.1
  have hi : p.toNat + 1 ≤ (c6iMetalLayout.slotBase i).toNat + c6iMetalLayout.slotSize i := inside.2
  have high := (Direct.HighCopy.slot i lo hi).lo
  have data : Direct.HighCert.Read y.ram (Direct.HighCopy.kva p) p 1 :=
    Direct.HighCopy.slot_region lo hi back
  have stable : Direct.HighCert.Dma p → D p := by unfold Direct.HighCert.Dma; omega
  refine HighCert.ATrackT.bind (k := 1)
    (HighCert.ATrackT.ofStack (UserCopy.Str.direct_map a pc pa high) kfree) ?_
  intro u h
  obtain ⟨b,ip,ptr,mem⟩ := h
  refine HighCert.ATrackT.memory (HighCert.ip205e1c p stable)
    (fun c _ => SysTransition.read8_private p 1 _ _ fun j hj => by
      have : j = 0 := by omega
      subst this; simpa [bump] using priv c)
    ip ?_ (by intro _ _ _ h; contradiction) (fun _ => Kernel.Proofs.Direct.PrepCopy.Pipe.silentOK)
    (tame_pc (by decide) mxField_rfl) fun _ => ?_
  · change Direct.HighCert.Read u.ram (u.regs[2]+0) p 1
    simpa [mem,ptr] using data
  apply HighCert.ATrackT.done
  refine ⟨⟨?_,?_,?_,?_,?_,?_⟩,?_,?_,?_⟩
  all_goals simp [Direct.HighCert.Form.read8,Effect.apply,Write.ram,View.put,gprNumber,
    AddrMode.tail,Disp.bytes,b.sp,b.bp,b.slot,b.va,b.len,b.pos,mem,ip]

theorem storeTame (pc : y.pc = 0x205e1f) (a : Live i s k x y)
    (byte : y.regs[1].setWidth 8 = v)
    (stack : Inside Workspace s 64) (ptr : memLoad y.ram s 64 = x.regs[6])
    (out : Inside Workspace (x.regs[6]+k) 1) (away : ¬ K (x.regs[6]+k)) :
    HighCert.ATrackT C K D J 8 y (Stored i s k v x y) := by
  have inp : Inside Inputs s 8 := by
    simpa using (stack.sub 0 8 (by decide)).mono fun _ => Workspace.input
  have off : y.regs[5]+0xffffffffffffffd0#64 = s := by rw [a.bp]; simp [BitVec.add_assoc]
  apply HighCert.ATrackT.atPc pc
  t_reg UserCopy.Str.ip205e1f with [Direct.Form.load64,off,ptr]
  · first | exact inp | slot_guard [off]
  t_store UserCopy.Str.ip205e23 tamed (tame_auto UserCopy.Str.ip205e23 rfl mxField_rfl)
    avoiding ?_ with [a.pos,byte]
  · first | exact out | slot_guard [a.pos]
  · exact away
  t_step UserCopy.Str.ip205e26
  t_reg UserCopy.Str.ip205e28 with [Direct.PrepCert.Form.testBytes,byte]
  t_reg UserCopy.Str.ip205e2a with [Direct.PrepCert.Form.setByte,Direct.PrepParams.byteWrite,test_byte]
  t_reg UserCopy.Str.ip205e2d with [test_byte,a.pos]
  t_reg UserCopy.Str.ip205e31 with [Direct.PrepMap.test32]
  t_jcc UserCopy.Str.ip205e33 to 0x205e50 else 0x205e35
  apply HighCert.ATrackT.done
  refine ⟨⟨?_,?_,?_,?_,?_,?_⟩,?_,?_,?_⟩
  all_goals simp [a.sp,a.bp,a.slot,a.va,a.len,a.pos,test_result]
  all_goals try (intro eq; simp [eq])

end Kernel.Proofs.Direct.SlotModel.StackCopy.UserCopy.Str
