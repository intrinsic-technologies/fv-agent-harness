import Kernel.Proofs.LoaderBoundaryPivot
import Kernel.Proofs.LoaderBoundaryLogRules

namespace Kernel.Proofs.Direct.SlotModel.LoaderBoundary
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform
open Kernel.Proofs.Direct.Schedule
open Direct.LoaderBoundary (LogCert)
open SlotModel.SysTransition
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

theorem logLoadRsp (rs : Regs) (flags : Addr) (m : Ram) (v : Addr)
    (sp : rs[4] = 0x123fff8) (rd : memLoad m 0x62a980 64 = v) :
    LogCert Site 1 ⟨0x207080,rs,flags,m⟩ (fun y =>
      y = ⟨0x207086,Vector.set rs (gprIndex 4) 0x123fff0,flags,memStore m 0x123fff0 v⟩) := by
  let t : View := ⟨0x207080,rs,flags,m⟩
  have addr : (0x207080 : Addr)+6+(0x4238fa#32).signExtend 64 = 0x62a980 := by decide +kernel
  have eff (q : Sample) : (Form.pushRip 0x4238fa).eval t q =
      ⟨0x207086,Vector.set rs (gprIndex 4) 0x123fff0,flags,.store 0x123fff0 v⟩ := by
    change Effect.mk (0x207080+6) (Vector.set rs (gprIndex 4) (rs[4]-8)) flags
      (.store (rs[4]-8) (memLoad m (0x207080+6+(0x4238fa#32).signExtend 64) 64)) = _
    rw [sp,addr,rd]
    rfl
  refine LogCert.issue ip207080 rfl ?_ ?_ (fun q => ?_)
  · change Inside Inputs (0x207080+6+(0x4238fa#32).signExtend 64) 8 ∧
      Inside Workspace (rs[4]-8) 8
    rw [sp,addr]
    constructor <;> slot_guard []
  · intro q
    change NicExec.SafeJournal ((Form.pushRip 0x4238fa).eval t q).write.journal
    rw [eff]
    exact .store (by decide) (by decide)
  · change LogCert Site 0 (((Form.pushRip 0x4238fa).eval t q).apply t) _
    rw [eff]
    exact .done rfl

theorem logPushHeader (x : View) :
    LogCert Site 6 (pushing x 1 0x207080 0x123fff8) (fun y => y = pushing x 7 0x207092 0x123ffc8) := by
  unfold pushing
  apply LogCert.bind (k := 5) (logLoadRsp (x.put 4 0x123fff8) x.flags _ _ (by simp [View.put]) (saved_stack_pointer x))
  rintro _ rfl
  slot_log_step ip207086 with []
  · slot_guard []
  slot_log_step ip207088 with []
  · slot_guard []
  slot_log_step ip20708a with []
  · slot_guard []
  slot_log_step ip20708b with []
  · slot_guard []
  slot_log_step ip20708d with []
  · slot_guard []
  apply LogCert.done
  simp [stackWords,cell,stackTF,trapWord]

theorem logHeader {x : View} (pc : x.pc = 0x207070) :
    LogCert Site 9 x (fun y => y = pushing x 7 0x207092 0x123ffc8) :=
  (logPivot pc).bind (k := 6) fun _ eq => eq.symm ▸ logPushHeader x

theorem logLow (x : View) :
    LogCert Site 7 (pushing x 7 0x207092 0x123ffc8)
      (fun y => y = pushing x 14 0x207099 0x123ff90) := by
  unfold pushing
  slot_log_step ip207092 with []
  · slot_guard []
  slot_log_step ip207093 with []
  · slot_guard []
  slot_log_step ip207094 with []
  · slot_guard []
  slot_log_step ip207095 with []
  · slot_guard []
  slot_log_step ip207096 with []
  · slot_guard []
  slot_log_step ip207097 with []
  · slot_guard []
  slot_log_step ip207098 with []
  · slot_guard []
  apply LogCert.done
  simp [stackWords,cell,stackTF,trapWord]

theorem logHigh (x : View) :
    LogCert Site 11 (pushing x 14 0x207099 0x123ff90) (AtDispatch x) := by
  unfold pushing
  slot_log_step ip207099 with []
  · slot_guard []
  slot_log_step ip20709b with []
  · slot_guard []
  slot_log_step ip20709d with []
  · slot_guard []
  slot_log_step ip20709f with []
  · slot_guard []
  slot_log_step ip2070a1 with []
  · slot_guard []
  slot_log_step ip2070a3 with []
  · slot_guard []
  slot_log_step ip2070a5 with []
  · slot_guard []
  slot_log_step ip2070a7 with []
  · slot_guard []
  slot_log_step ip2070a9 with []
  slot_log_step ip2070aa with []
  refine LogCert.call ip2070ad 0x200c70 0x2070b2 (by decide +kernel) rfl (by decide) rfl ?_ ?_ ?_
  all_goals try direct_normalize
  · slot_guard []
  · exact .store (by decide) (by decide)
  apply LogCert.done
  refine ⟨rfl,?_,?_,?_,rfl,?_⟩
  · simp
  · simp [stackTF]
  · intro j hj keep
    simp at keep
    simp [Ne.symm keep.1,Ne.symm keep.2]
  · simp [dispatchStack,stackWords,cell,stackTF,trapWord]

theorem logEntry {x : View} (pc : x.pc = 0x207070) : LogCert Site 27 x (AtDispatch x) := by
  apply LogCert.bind (k := 18) (logHeader pc)
  rintro _ rfl
  apply LogCert.bind (k := 11) (logLow x)
  rintro _ rfl
  exact logHigh x

end Kernel.Proofs.Direct.SlotModel.LoaderBoundary
