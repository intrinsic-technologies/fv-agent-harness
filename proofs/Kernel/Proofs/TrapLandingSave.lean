import Kernel.Proofs.TrapLandingSites
import Kernel.Proofs.Readback

namespace Kernel.Proofs.Direct.SlotModel.TrapLanding
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

def lowStack (x : View) : Ram :=
  memStore (memStore (memStore (memStore (memStore (memStore (memStore
    x.ram 0x123ffc0 x.regs[0]) 0x123ffb8 x.regs[3]) 0x123ffb0 x.regs[1])
      0x123ffa8 x.regs[2]) 0x123ffa0 x.regs[6]) 0x123ff98 x.regs[7]) 0x123ff90 x.regs[5]

def highStack (x : View) : Ram :=
  memStore (memStore (memStore (memStore (memStore (memStore (memStore (memStore (memStore
    x.ram 0x123ff88 x.regs[8]) 0x123ff80 x.regs[9]) 0x123ff78 x.regs[10])
      0x123ff70 x.regs[11]) 0x123ff68 x.regs[12]) 0x123ff60 x.regs[13])
        0x123ff58 x.regs[14]) 0x123ff50 x.regs[15]) 0x123ff48 0x20749b#64

def savedLow (x : View) : View :=
  ⟨0x207483,x.put 4 0x123ff90,x.flags,lowStack x⟩

theorem save_low {x : View} (pc : x.pc = 0x20747c) (sp : x.regs[4] = 0x123ffc8) :
    Cert 7 x (fun y => y = savedLow x) := by
  apply Cert.atPc pc
  slot_step ip20747c with [sp]
  · slot_guard [sp]
  slot_step ip20747d with [sp]
  · slot_guard [sp]
  slot_step ip20747e with [sp]
  · slot_guard [sp]
  slot_step ip20747f with [sp]
  · slot_guard [sp]
  slot_step ip207480 with [sp]
  · slot_guard [sp]
  slot_step ip207481 with [sp]
  · slot_guard [sp]
  slot_step ip207482 with [sp]
  · slot_guard [sp]
  apply Cert.done
  simp [savedLow,lowStack,View.put]

structure Dispatch (x y : View) : Prop where
  pc : y.pc = 0x200d00
  sp : y.regs[4] = 0x123ff48
  arg : y.regs[7] = 0x123ff50
  keep : KeepsRegs [4,7] x.regs y.regs
  flags : y.flags = x.flags
  ram : y.ram = highStack (savedLow x)

theorem save_high (x : View) : Cert 10 (savedLow x) (Dispatch x) := by
  unfold savedLow
  slot_step ip207483 with []
  · slot_guard []
  slot_step ip207485 with []
  · slot_guard []
  slot_step ip207487 with []
  · slot_guard []
  slot_step ip207489 with []
  · slot_guard []
  slot_step ip20748b with []
  · slot_guard []
  slot_step ip20748d with []
  · slot_guard []
  slot_step ip20748f with []
  · slot_guard []
  slot_step ip207491 with []
  · slot_guard []
  slot_step ip207493 with []
  refine Cert.call ip207496 0x200d00 0x20749b (by decide +kernel) (by decide) (by decide)
    rfl ?_ ?_
  all_goals try direct_normalize
  · slot_guard []
  apply Cert.done
  refine ⟨rfl,?_,?_,?_,rfl,?_⟩
  · simp
  · simp
  · intro j hj keep
    simp at keep
    simp [Ne.symm keep.1,Ne.symm keep.2]
  · simp [savedLow,highStack,View.put]

theorem call_dispatch {x : View} (pc : x.pc = 0x20747c) (sp : x.regs[4] = 0x123ffc8) :
    Cert 17 x (Dispatch x) :=
  (save_low pc sp).bind (m := 10) (fun _ eq => eq.symm ▸ save_high x)

theorem Dispatch.frame {x y : View} (h : Dispatch x y) :
    Frame (fun p => ¬Window 0x123ff48 128 p) x.ram y.ram := by
  rw [h.ram]
  direct_frame [highStack,savedLow,lowStack]

theorem Dispatch.ret {x y : View} (h : Dispatch x y) :
    memLoad y.ram 0x123ff48 64 = 0x20749b := by
  rw [h.ram]
  exact read_back _ _ _ (by decide) (by decide)

theorem Dispatch.vector {x y : View} (h : Dispatch x y) :
    memLoad y.ram 0x123ffc8 64 = memLoad x.ram 0x123ffc8 64 := by
  rw [h.ram]
  direct_readback [highStack,savedLow,lowStack]

theorem to_exit {x : View} (pc : x.pc = 0x20749b) :
    Cert 1 x (fun y => y = {x with pc := 0x2070b7}) :=
  Cert.jump ip20749b 0x2070b7 (by decide +kernel) (by decide) pc (.done rfl)

end Kernel.Proofs.Direct.SlotModel.TrapLanding
