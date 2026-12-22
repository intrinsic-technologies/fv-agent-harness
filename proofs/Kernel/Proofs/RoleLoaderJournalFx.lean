import Kernel.Proofs.RoleLoaderJournalRoot
import Kernel.Proofs.RoleLoaderInit

namespace Kernel.Proofs.Direct.RoleLoader.Journal
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open scoped X86.Runtime.Syntax X86.Machine.Hardware
open NicExec (GuardCert SafeJournal)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

variable {r : Role} {w : InitialWorld} {x y z t a : View} {i : Fin 16}

theorem jump {n : Nat} {Q : View → Prop} {x : View} {pc : Addr}
    {len : Nat} {bs : List UInt8} {delta : Addr}
    (site : Site pc (Form.jump len bs delta)) (dest : Addr)
    (hd : pc + BitVec.ofNat 64 len + delta = dest) (low : dest.toNat < 2^30)
    (ip : x.pc = pc) (cont : GuardCert n {x with pc := dest} Q) : GuardCert (n+1) x Q := by
  refine .issue site ip ?_ (fun _ => .nil) fun _ => ?_
  · change (x.pc + BitVec.ofNat 64 len + delta).toNat < 2^30
    rw [ip,hd]; exact low
  · change GuardCert n {x with pc := x.pc + BitVec.ofNat 64 len + delta} Q
    rw [ip,hd]; exact cont

theorem init_pop (args : FxArgs r x y) (orig : ImageRegs w r t)
    (words : UserCopy.Words 0x123ff68 0x2081b5 t y.ram) :
    GuardCert 7 y (FxJump w r y) := by
  have bp : memLoad y.ram 0x123ff90#64 64 = 0x123ffc0 := words.bp.trans orig.bp
  have bx : memLoad y.ram 0x123ff68#64 64 = r.argv0 := words.bx.trans orig.namePtr
  have slot : memLoad y.ram 0x123ff80#64 64 = bump r.slot.val := words.r14.trans orig.slot
  have src : memLoad y.ram 0x123ff88#64 64 = r.source := words.r15.trans orig.src
  have len : memLoad y.ram 0x123ff70#64 64 = bump (r.bytes w).size := words.r12.trans orig.len
  apply GuardCert.atPc args.pc
  journal_direct_step ip200e91 with []
  · direct_guard [args.sp]
  journal_reg_step ip200e92 with [args.sp]
  · direct_guard [args.sp]
  journal_reg_step ip200e94 with [args.sp]
  · direct_guard [args.sp]
  journal_reg_step ip200e96 with [args.sp]
  · direct_guard [args.sp]
  journal_reg_step ip200e98 with [args.sp]
  · direct_guard [args.sp]
  journal_direct_step ip200e9a with []
  · direct_guard [args.sp]
  refine jump ip200e9b 0x206e60 (by decide +kernel) (by decide) rfl ?_
  apply GuardCert.done
  refine ⟨rfl,by simp,?_,?_,?_,⟨?_,?_,?_,?_,?_⟩,rfl⟩
  · simpa using args.dst
  · simpa using args.src
  · simpa using args.len
  · simpa using bp
  · simpa using bx
  · simpa using slot
  · simpa using src
  · simpa using len

theorem init_copy [Kernel.Proofs.NetworkConfig] (args : FxArgs r x y) (orig : ImageRegs w r t)
    (words : UserCopy.Words 0x123ff68 0x2081b5 t y.ram) (code : Immutable y.ram) :
    GuardCert 2576 y (FxReturn w r y) := by
  refine (init_pop args orig words).bind (m := PrepCopy.Bus.cost 512) fun z jump => ?_
  have stack : Scratch 0x123ff90 := ⟨by decide,by decide⟩
  have rom : Immutable z.ram := by rw [jump.mem]; exact code
  have ret : memLoad z.ram (0x123ff90+8) 64 = 0x2081b5 := by rw [jump.mem]; exact words.target
  have call := fx_caller stack jump.pc jump.sp jump.dst jump.src jump.len (by decide) ret
  apply (fx_copy call stack).weaken
  intro u copy
  refine ⟨copy.pc,copy.sp,jump.regs.afterCopy copy.regs,fx_copied rom copy,?_⟩
  rw [← jump.mem]; exact copy.frame

theorem init_finish [Kernel.Proofs.NetworkConfig] (call : InitCall w r a x) (cl : Cleared r x y) (pub : Publication r y z)
    (layout : UserMap.LayoutWords x.ram) (code : Immutable x.ram)
    (loading : Registry.Loading r.slot.val x.ram) : GuardCert 2591 z (Initialized w r x) := by
  refine (install_root pub.pc pub.sp pub.regs (pub.layout cl layout)).bind
    (m := 2582) fun t rt => ?_
  refine (prepare_fx rt).bind (m := 2576) fun u arg => ?_
  apply (init_copy arg call.regs (arg.words rt pub cl) (arg.code rt pub cl code)).weaken
  intro v out
  exact ⟨out.pc,out.sp,out.regs,out.fx,out.root arg rt.root,out.cwd arg,
    out.loading arg rt (pub.loading cl loading),out.refs arg rt pub cl⟩

end Kernel.Proofs.Direct.RoleLoader.Journal
