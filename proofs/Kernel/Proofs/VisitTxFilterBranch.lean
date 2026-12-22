import Kernel.Proofs.VisitTxFilterRead

namespace Kernel.Proofs.Direct.SlotModel.EgressRun.Filter.VisitTx
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.World
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

variable {w : InitialWorld} {x : View} {n : Nat} {pc : Addr} {Q : View → Prop}
  {c : BitVec 4}

theorem jcc {d : BitVec 8} (site : Site pc (Form.jcc c d))
    (dest fall : Addr) (hd : pc+2+d.signExtend 64 = dest) (hf : pc+2 = fall)
    (low : dest.toNat < 2^30) (skip : pc ≠ 0x205b90 ∧ pc ≠ 0x202310) (ip : x.pc = pc)
    (cont : Run w n {x with pc := if condHolds c (StatusFlags.ofRFLAGS x.flags)
        then dest else fall} Q) : Run w (n+1) x Q := by
  refine .low ⟨skip.1,skip.2,rfl⟩ site ip ?_ (fun _ => trivial) fun _ => ?_
  · change _ → (x.pc + 2 + d.signExtend 64).toNat < 2^30
    rw [ip,hd]; exact fun _ => low
  · change Run w n {x with pc := if condHolds c (StatusFlags.ofRFLAGS x.flags)
          then x.pc + 2 + d.signExtend 64 else x.pc+2} Q
    rw [ip,hd,hf]; exact cont

theorem jcc32 {d : BitVec 32} (site : Site pc (Form.jcc32 c d))
    (dest fall : Addr) (hd : pc+6+d.signExtend 64 = dest) (hf : pc+6 = fall)
    (low : dest.toNat < 2^30) (skip : pc ≠ 0x205b90 ∧ pc ≠ 0x202310) (ip : x.pc = pc)
    (cont : Run w n {x with pc := if condHolds c (StatusFlags.ofRFLAGS x.flags)
        then dest else fall} Q) : Run w (n+1) x Q := by
  refine .low ⟨skip.1,skip.2,rfl⟩ site ip ?_ (fun _ => trivial) fun _ => ?_
  · change _ → (x.pc + 6 + d.signExtend 64).toNat < 2^30
    rw [ip,hd]; exact fun _ => low
  · change Run w n {x with pc := if condHolds c (StatusFlags.ofRFLAGS x.flags)
          then x.pc + 6 + d.signExtend 64 else x.pc+6} Q
    rw [ip,hd,hf]; exact cont

theorem ret (site : Site pc Form.ret) (skip : pc ≠ 0x205b90 ∧ pc ≠ 0x202310) (ip : x.pc = pc)
    (g : Inside Inputs x.sp 8) (rd : memLoad x.ram x.sp 64 = 0x209523)
    (post : Q ⟨0x209523,x.put 4 (x.sp+8),x.flags,x.ram⟩) :
    Run w 1 x Q := by
  have lo : (0x209523 : Addr).toNat < 2^30 := by decide
  refine .low ⟨skip.1,skip.2,rfl⟩ site ip ⟨g,rd.symm ▸ lo⟩ (fun _ => trivial) fun _ => .done ?_
  change Q ⟨memLoad x.ram x.sp 64,x.put 4 (x.sp+8),x.flags,x.ram⟩
  rw [rd]; exact post

end Kernel.Proofs.Direct.SlotModel.EgressRun.Filter.VisitTx
