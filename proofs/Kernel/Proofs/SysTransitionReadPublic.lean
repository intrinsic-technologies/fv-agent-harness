import Kernel.Proofs.HighCertPublicTrack
import Kernel.Proofs.SysTransitionReadWrappers
import Kernel.Proofs.SysTransitionFillSlot
import Kernel.Proofs.SysTransitionReadCallTame

namespace Kernel.Proofs.Direct.PrepCopy.Pipe

open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform

open Kernel.Proofs.Direct.SlotModel.PrepCopyPipe

open Kernel.Proofs.Direct.SlotModel.SysTransition (ParkKeep storeOK)

set_option autoImplicit false

set_option maxRecDepth 8192

set_option maxHeartbeats 400000

variable {w : Kernel.Spec.World.InitialWorld} {C : Prop} {K D : Addr → Prop} {J : Addr → UInt8 → Prop}

theorem tameJumpP {n : Nat} {x : View} {Q : View → Prop} {pc : Addr} {len : Nat}
    {bs : List UInt8} {delta : Addr}
    (site : SlotModel.Site pc (Form.jump len bs delta))
    (tame : SlotModel.StackCopy.Tame pc (Form.jump len bs delta))
    (dest : Addr) (hd : pc + BitVec.ofNat 64 len + delta = dest) (low : dest.toNat < 2^30)
    (ip : x.pc = pc) (cont : SlotModel.HighCert.ATrackTP w C K D J n {x with pc := dest} Q) :
    SlotModel.HighCert.ATrackTP w C K D J (n+1) x Q := by
  refine .issue site ip ?_ (fun _ => silentOK) tame fun _ => ?_
  · change (x.pc + BitVec.ofNat 64 len + delta).toNat < 2^30
    rw [ip,hd]; exact low
  · change SlotModel.HighCert.ATrackTP w C K D J n {x with pc := x.pc + BitVec.ofNat 64 len + delta} Q
    rw [ip,hd]; exact cont

theorem consumeTameP (p : Fin 16) (n : Nat) {x : View} (pc : x.pc = 0x20264f)
    (len : x.regs[3] = bump n) (count : x.regs[12] = countAddr p) :
    SlotModel.HighCert.ATrackTP w C (SlotModel.SysTransition.NonRow ParkKeep) D J 6 x (ConsumePost p n x) := by
  apply SlotModel.HighCert.ATrackTP.atPc pc
  refine SlotModel.HighCert.ATrackTP.issue ip20264f rfl ?_ (fun _ => silentOK)
    (SlotModel.StackCopy.tame_auto ip20264f rfl SlotModel.StackCopy.mxField_rfl) (fun _ => ?_)
  · tame_regs [RandomRun.load32X,count,head_back]
    exact (head_inside p).mono fun _ => SlotModel.Workspace.input
  tame_regs [RandomRun.load32X,count,head_back]
  refine SlotModel.HighCert.ATrackTP.issue ip202654 rfl ?_ (fun _ => silentOK)
    (SlotModel.StackCopy.tame_auto ip202654 rfl SlotModel.StackCopy.mxField_rfl) (fun _ => ?_)
  · tame_regs [PrepMap.add32,len,narrow,low32]
  tame_regs [PrepMap.add32,len,narrow,low32]
  refine SlotModel.HighCert.ATrackTP.issue ip202656 rfl ?_ (fun _ => silentOK)
    (SlotModel.StackCopy.tame_auto ip202656 rfl SlotModel.StackCopy.mxField_rfl) (fun _ => ?_)
  · tame_regs [PrepPci.andEax,and_value,low32]
  tame_regs [PrepPci.andEax,and_value,low32]
  refine SlotModel.HighCert.ATrackTP.issue ip20265b rfl ?_ ?_
    (SlotModel.StackCopy.tame_auto ip20265b rfl SlotModel.StackCopy.mxField_rfl) (fun _ => ?_)
  · tame_regs [count,head_back,low32]
    exact head_inside p
  · intro sample
    tame_regs [count,head_back,low32]
    exact storeOK fun i hi => SlotModel.SysTransition.ParkKeep.nonRow_head p (by omega)
  tame_regs [count,head_back,low32]
  refine SlotModel.HighCert.ATrackTP.issue ip202660 rfl ?_ ?_
    (SlotModel.StackCopy.tame_auto ip202660 rfl SlotModel.StackCopy.mxField_rfl) (fun _ => ?_)
  · tame_regs [subMem32,count,len,narrow]
    exact count_inside p
  · intro sample
    tame_regs [subMem32,count,len,narrow]
    exact storeOK fun i hi => SlotModel.SysTransition.ParkKeep.nonRow_count p (by omega)
  tame_regs [subMem32,count,len,narrow]
  refine tameJumpP ip202664 (SlotModel.StackCopy.tame_auto ip202664 rfl SlotModel.StackCopy.mxField_rfl) 0x2026fb
    (by decide +kernel) (by decide) rfl (.done ?_)
  have sep := headerSep p
  have rd (v : BitVec 32) := read_past x.ram (headAddr p) v (countAddr p) 32 sep
  rw [rd]
  refine ⟨rfl,?_,rfl,consume_frame _ _ _,fun q hq =>
    memStore_isSome _ _ _ _ (memStore_isSome _ _ _ _ hq)⟩
  intro j hj keep
  have ne : 0 ≠ j := fun h => keep (by simp [h])
  simp [ne]

theorem tameJccP {n : Nat} {x : View} {Q : View → Prop} {pc : Addr} {c : BitVec 4} {d : BitVec 8}
    (site : SlotModel.Site pc (Form.jcc c d)) (tame : SlotModel.StackCopy.Tame pc (Form.jcc c d))
    (target fall : Addr) (hd : pc+2+d.signExtend 64 = target) (hf : pc+2 = fall)
    (low : target.toNat < 2^30) (ip : x.pc = pc)
    (cont : SlotModel.HighCert.ATrackTP w C K D J n
      {x with pc := if condHolds c (StatusFlags.ofRFLAGS x.flags) then target else fall} Q) :
    SlotModel.HighCert.ATrackTP w C K D J (n+1) x Q := by
  refine .issue site ip ?_ (fun _ => silentOK) tame fun _ => ?_
  · change _ → (x.pc + 2 + d.signExtend 64).toNat < 2^30
    rw [ip,hd]; exact fun _ => low
  · change SlotModel.HighCert.ATrackTP w C K D J n
      {x with pc := if condHolds c (StatusFlags.ofRFLAGS x.flags) then (x.pc + 2 + d.signExtend 64) else (x.pc+2)} Q
    rw [ip,hd,hf]; exact cont

variable {p : Fin 16} {n k : Nat} {x y : View}

theorem readEntryTameP (pos : 0 < n) (pc : x.pc = 0x2025fe) (pipe : x.regs[13] = delta p) :
    SlotModel.HighCert.ATrackTP w C ParkKeep D J 4 x (Reading p n x 0) := by
  apply SlotModel.HighCert.ATrackTP.atPc pc
  refine SlotModel.HighCert.ATrackTP.issue ip2025fe rfl ?_ (fun _ => silentOK)
    (SlotModel.StackCopy.tame_auto ip2025fe rfl SlotModel.StackCopy.mxField_rfl) (fun _ => ?_)
  · tame_regs [pipe,count_delta]
  tame_regs [pipe,count_delta]
  refine SlotModel.HighCert.ATrackTP.issue ip202605 rfl ?_ (fun _ => silentOK)
    (SlotModel.StackCopy.tame_auto ip202605 rfl SlotModel.StackCopy.mxField_rfl) (fun _ => ?_)
  · tame_regs [RandomRun.load32X,pipe,head_delta]
    exact (head_inside p).mono fun _ => SlotModel.Workspace.input
  tame_regs [RandomRun.load32X,pipe,head_delta]
  refine SlotModel.HighCert.ATrackTP.issue ip20260c rfl ?_ (fun _ => silentOK)
    (SlotModel.StackCopy.tame_auto ip20260c rfl SlotModel.StackCopy.mxField_rfl) (fun _ => ?_)
  · tame_regs []
  tame_regs []
  refine SlotModel.HighCert.ATrackTP.issue ip20260e rfl ?_ (fun _ => silentOK)
    (SlotModel.StackCopy.tame_auto ip20260e rfl SlotModel.StackCopy.mxField_rfl) (fun _ => ?_)
  · tame_regs []
  tame_regs []
  apply SlotModel.HighCert.ATrackTP.done
  refine ⟨?_,?_,?_,?_,?_,Transfer.start⟩
  · simp [next,Ne.symm (Nat.ne_of_gt pos)]
  · simp [head]
  · simp [bump]
  · simp
  · intro j hj keep
    simp at keep
    obtain ⟨a,b,_,d⟩ := keep
    simp [Ne.symm a,Ne.symm b,Ne.symm d]

theorem readStepTameP (size : n ≤ 4096) (len : x.regs[3] = bump n)
    (pipe : x.regs[13] = delta p) (lt : k < n) (h : Reading p n x k y) :
    SlotModel.HighCert.ATrackTP w C ParkKeep D J 7 y (Reading p n x (k+1)) := by
  have pc : y.pc = 0x202610 := h.pc.trans (by simp [next, Nat.ne_of_lt lt])
  have r13 := (h.regs 13 (by decide) (by decide)).trans pipe
  have rbx := (h.regs 3 (by decide) (by decide)).trans len
  have hi : k < 4096 := Nat.lt_of_lt_of_le lt size
  apply SlotModel.HighCert.ATrackTP.atPc pc
  refine SlotModel.HighCert.ATrackTP.issue ip202610 rfl ?_ (fun _ => silentOK)
    (SlotModel.StackCopy.tame_auto ip202610 rfl SlotModel.StackCopy.mxField_rfl) (fun _ => ?_)
  · tame_regs [PrepMap.lea32,leaSpec,h.ax,h.cx]
  tame_regs [PrepMap.lea32,leaSpec,h.ax,h.cx]
  refine SlotModel.HighCert.ATrackTP.issue ip202613 rfl ?_ (fun _ => silentOK)
    (SlotModel.StackCopy.tame_auto ip202613 rfl SlotModel.StackCopy.mxField_rfl) (fun _ => ?_)
  · tame_regs [PrepMemory.andImm32,and_value,low32]
  tame_regs [PrepMemory.andImm32,and_value,low32]
  refine SlotModel.HighCert.ATrackTP.issue ip202619 rfl ?_ (fun _ => silentOK)
    (SlotModel.StackCopy.tame_auto ip202619 rfl SlotModel.StackCopy.mxField_rfl) (fun _ => ?_)
  · tame_regs [read8X,r13]
    rw [ring_address]
    exact (ring_inside p (head x.ram p) k).mono fun _ => SlotModel.Workspace.input
  tame_regs [read8X,r13]
  rw [ring_address]
  refine SlotModel.HighCert.ATrackTP.issue ip202622 rfl ?_ ?_
    (SlotModel.StackCopy.tame_auto ip202622 rfl SlotModel.StackCopy.mxField_rfl) (fun _ => ?_)
  · tame_regs [h.cx,scratch_ea]
    exact buf_inside hi
  · intro sample
    tame_regs [h.cx,scratch_ea]
    exact SlotModel.SysTransition.storeOK (scratch_away hi)
  tame_regs [h.cx,scratch_ea]
  refine SlotModel.HighCert.ATrackTP.issue ip202628 rfl ?_ (fun _ => silentOK)
    (SlotModel.StackCopy.tame_auto ip202628 rfl SlotModel.StackCopy.mxField_rfl) (fun _ => ?_)
  · tame_regs [h.cx,bump_next]
  tame_regs [h.cx,bump_next]
  refine SlotModel.HighCert.ATrackTP.issue ip20262b rfl ?_ (fun _ => silentOK)
    (SlotModel.StackCopy.tame_auto ip20262b rfl SlotModel.StackCopy.mxField_rfl) (fun _ => ?_)
  · tame_regs [rbx,bump_next]
  tame_regs [rbx,bump_next]
  refine tameJccP ip20262e (SlotModel.StackCopy.tame_auto ip20262e rfl SlotModel.StackCopy.mxField_rfl)
    0x202610 0x202630 (by decide +kernel) rfl (by decide) rfl ?_
  direct_normalize
  apply SlotModel.HighCert.ATrackTP.done
  refine ⟨?_,?_,?_,?_,?_,ReadBytes.step h.mem hi⟩
  · exact forward_branch _ _ lt (by omega)
  · simp [h.ax]
  · simp
  · simp [h.count]
  · intro j hj keep
    have rc : 1 ≠ j := fun e => keep (by simp [e])
    have rd : 2 ≠ j := fun e => keep (by simp [e])
    simp [rc,rd]
    exact h.regs j hj keep

theorem readFinishTameP (size : n ≤ 4096) (len : x.regs[3] = bump n)
    (h : Reading p n x n y) :
    SlotModel.HighCert.ATrackTP w C ParkKeep D J 4 y (ReadPost p n x) := by
  have pc : y.pc = 0x202630 := h.pc.trans (by simp [next])
  have rbx := (h.regs 3 (by decide) (by decide)).trans len
  apply SlotModel.HighCert.ATrackTP.atPc pc
  refine SlotModel.HighCert.ATrackTP.issue ip202630 rfl ?_ (fun _ => silentOK)
    (SlotModel.StackCopy.tame_auto ip202630 rfl SlotModel.StackCopy.mxField_rfl) (fun _ => ?_)
  · tame_regs []
  tame_regs []
  refine SlotModel.HighCert.ATrackTP.issue ip202635 rfl ?_ (fun _ => silentOK)
    (SlotModel.StackCopy.tame_auto ip202635 rfl SlotModel.StackCopy.mxField_rfl) (fun _ => ?_)
  · tame_regs []
  tame_regs []
  refine SlotModel.HighCert.ATrackTP.issue ip202638 rfl ?_ (fun _ => silentOK)
    (SlotModel.StackCopy.tame_auto ip202638 rfl SlotModel.StackCopy.mxField_rfl) (fun _ => ?_)
  · tame_regs []
  tame_regs []
  refine SlotModel.HighCert.ATrackTP.issue ip20263b rfl ?_ (fun _ => silentOK)
    (SlotModel.StackCopy.tame_auto ip20263b rfl SlotModel.StackCopy.mxField_rfl) (fun _ => ?_)
  · tame_regs [rbx]
  tame_regs [rbx]
  apply SlotModel.HighCert.ATrackTP.done
  refine ⟨rfl,?_,?_,?_,?_,?_,?_,h.mem.frame size,Transfer.copied h.mem,Transfer.present h.mem⟩
  · simp [h.count]
  · simp [buf]
  · simp
  · simp
    exact h.regs 15 (by decide) (by decide)
  · simp
    exact h.regs 14 (by decide) (by decide)
  · intro j hj keep
    simp at keep
    obtain ⟨a,b,c,d,e,f⟩ := keep
    simp [Ne.symm b,Ne.symm c,Ne.symm d,Ne.symm e]
    exact h.regs j hj (by simp [a,b,c,f])

theorem readTameP (p : Fin 16) (n : Nat) {x : View} (pos : 0 < n) (size : n ≤ 4096)
    (pc : x.pc = 0x2025fe) (len : x.regs[3] = bump n) (pipe : x.regs[13] = delta p) :
    SlotModel.HighCert.ATrackTP w C ParkKeep D J (4+(7*n+4)) x (ReadPost p n x) := by
  refine (readEntryTameP pos pc pipe).bind fun y entry => ?_
  exact (SlotModel.HighCert.ATrackTP.iterate (Reading p n x) (readStepTameP size len pipe) n
    (Nat.zero_add _) entry).bind fun _ h => readFinishTameP size len h

end Kernel.Proofs.Direct.PrepCopy.Pipe

namespace Kernel.Proofs.Direct.SlotModel.SysTransition

open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform

open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution

open Kernel.Spec.Guarantees.Definitions Kernel.Spec.Guarantees.Transport

open DwordCompare.Write

set_option autoImplicit false

set_option maxRecDepth 8192

set_option maxHeartbeats 400000

variable {w : Kernel.Spec.World.InitialWorld} {C : Prop} {K D : Addr → Prop} {J : Addr → UInt8 → Prop} {x : View}

theorem update_offsetP (pc : x.pc = 0x2026f6) (area : Inside Workspace (x.regs[12]+16) 8)
    (away : ∀ i, i < 8 → ¬ ParkKeep (x.regs[12] + 16 + BitVec.ofNat 64 i)) :
    HighCert.ATrackTP w C ParkKeep D J 1 x (fun y => y.pc = 0x2026fb ∧ y.regs = x.regs ∧
      y.ram = memStore x.ram (x.regs[12]+16) (memLoad x.ram (x.regs[12]+16) 64 + x.regs[3])) := by
  apply HighCert.ATrackTP.atPc pc
  refine HighCert.ATrackTP.issue SysRead.ip2026f6 rfl ?_ ?_ ip2026f6_tame (fun _ => ?_)
  · direct_regs [addReg64,Direct.Form.add_value]
    exact area
  · intro sample
    direct_regs [addReg64,Direct.Form.add_value]
    exact storeOK away
  · direct_regs [addReg64,Direct.Form.add_value]
    exact .done ⟨rfl,rfl,rfl⟩

theorem advance_tameP {y : View} {s ret : Addr} {j : Fin 128}
    (h : SysRead.Caller s ret x) (st : SysRead.Stack s) (pc : y.pc = 0x2026f6)
    (sp : y.regs[4] = s) (words : Direct.UserCopy.Words (s+8) ret x y.ram)
    (ptr : y.regs[12] = openFileAddr .pinned j.val) :
    HighCert.ATrackTP w C ParkKeep D J 11 y (fun z => SysRead.Returned s ret y.regs[3] x z ∧
      z.ram = memStore y.ram (openFileAddr .pinned j.val+16)
        (memLoad y.ram (openFileAddr .pinned j.val+16) 64 + y.regs[3])) := by
  have area : Inside Workspace (y.regs[12]+16) 8 := by
    rw [ptr]
    exact (SysRead.record_area j).sub 16 8 (by decide)
  have away : ∀ i, i < 8 → ¬ ParkKeep (y.regs[12] + 16 + BitVec.ofNat 64 i) := by
    rw [ptr]
    exact offset_away j
  refine HighCert.ATrackTP.bind (k := 10) (update_offsetP pc area away) ?_
  rintro u ⟨ip,regs,mem⟩
  rw [ptr] at mem
  have saved : Direct.UserCopy.Words (s+8) ret x u.ram := by
    have lo := st.lo
    have hi := st.hi
    have addr : (s+8).toNat = s.toNat+8 := addr_sum _ 8 (by omega)
    have recAddr := Direct.FsRecovery.reference_nat j.isLt
    have field : (openFileAddr .pinned j.val+16).toNat =
        (openFileAddr .pinned j.val).toNat + 16 := addr_sum _ 16 (by omega)
    refine UserCopy.Words.frame words h.upper ?_
    rw [mem]
    refine Frame.afterWrite _ _ _ (Frame.refl _) (by omega) ?_
    intro p hp lo hi
    unfold Window at hp
    omega
  have tail := StackCopy.Local.Kernel.Proofs.Direct.SlotModel.SysRead.return_value (y := u) h
    (by rw [regs,sp]) saved (StackCopy.Local.Kernel.Proofs.Direct.SlotModel.SysRead.success ip)
  refine (HighCert.ATrackTP.ofStack tail park_kstack).weaken ?_
  rintro z ⟨back,ram⟩
  rw [regs] at back
  exact ⟨back,ram.trans mem⟩

end Kernel.Proofs.Direct.SlotModel.SysTransition

namespace Kernel.Proofs.Direct.SlotModel

open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform

open scoped X86.Runtime.Syntax X86.Machine.Hardware

set_option autoImplicit false

set_option maxRecDepth 2048

set_option maxHeartbeats 400000

scoped macro "tame_stepP " site:term:max " with " "[" facts:term,* "]" : tactic => `(tactic|
  (refine HighCert.ATrackTP.issue $site ?_ ?_ (fun _ => Kernel.Proofs.Direct.PrepCopy.Pipe.silentOK)
     (StackCopy.tame_auto $site rfl StackCopy.mxField_rfl) (fun _ => ?_)
   case refine_1 => first | rfl | (direct_regs [$facts,*]; done)
   all_goals try direct_regs [Form.push,Form.pushX,Form.storeImm,Form.call,
     Form.store8X,Form.store8,Form.store32,Form.store64,Form.storeImm8,Form.storeImm32,
     Form.store32X,Form.orMem64,Direct.Form.cmpMem8,
     Direct.Form.imm32X,Direct.Form.subImm8,Direct.Form.mulImm32,Direct.Form.shiftCL,
     Direct.Form.sub_value,Direct.Form.mul_value,Direct.Form.jcc32,
     Direct.Form.jump,Direct.Form.jmp8,Direct.Form.jmp32,
     Direct.Form.move,Direct.Form.imm32,Direct.Form.xor32,Direct.Form.nop,
     Direct.Form.load32,Direct.Form.add8,Direct.Form.compare8,Direct.Form.jcc,
     Direct.Form.pop,Direct.Form.ret,Direct.Form.load64,Direct.Form.shl64,
     Direct.Form.or64,Direct.Form.read8,Direct.Form.rom8,Direct.Form.nop2,Direct.Form.cmp64,
     shortReg,nopMemLen,$facts,*]))

variable {w : Kernel.Spec.World.InitialWorld} {C : Prop} {K D : Addr → Prop} {J : Addr → UInt8 → Prop} {n : Nat} {x : View}
  {Q : View → Prop}

theorem tameCallP {d : BitVec 32} {pc : Addr} (site : Site pc (Form.call d)) (dest ret : Addr)
    (hd : pc+5+d.signExtend 64 = dest) (hf : pc+5 = ret) (low : dest.toNat < 2^30)
    (ip : x.pc = pc) (safe : Inside Workspace (x.sp-8) 8)
    (away : ∀ i, i < 8 → ¬ K (x.sp - 8 + BitVec.ofNat 64 i))
    (cont : HighCert.ATrackTP w C K D J n ⟨dest,x.put 4 (x.sp-8),x.flags,memStore x.ram (x.sp-8) ret⟩ Q) :
    HighCert.ATrackTP w C K D J (n+1) x Q := by
  refine .issue site ip ⟨safe,?_⟩ ?_ (StackCopy.tame_auto site rfl StackCopy.mxField_rfl) fun _ => ?_
  · rw [ip,hd]; exact low
  · intro _
    change ∀ p v, (p,v) ∈ (Write.store (x.sp-8) (x.pc+5)).journal → ¬ K p
    exact SysTransition.storeOK away
  · change HighCert.ATrackTP w C K D J n ⟨x.pc+5+d.signExtend 64,x.put 4 (x.sp-8),x.flags,
      memStore x.ram (x.sp-8) (x.pc+5)⟩ Q
    rw [ip,hd,hf]; exact cont

end Kernel.Proofs.Direct.SlotModel

namespace Kernel.Proofs.Direct.SlotModel.SysRead

open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform Kernel.Spec.Guarantees

open Kernel.Spec.Guarantees.Transport

open scoped X86.Machine.Hardware

open Kernel.Proofs.Direct.PrepCopy.Pipe (buf)

open Kernel.Proofs.Direct.SlotModel.SysTransition (ParkKeep)

set_option autoImplicit false

set_option maxRecDepth 2048

set_option maxHeartbeats 400000

local notation "lm" => KernelLinkMap.pinned

variable {w : Kernel.Spec.World.InitialWorld} {C : Prop} {D : Addr → Prop} {J : Addr → UInt8 → Prop} {s : Addr} {j : Fin 128}
  {x : View}

theorem call_fileTameP (st : Stack s) (pc : x.pc = 0x2026ba) (sp : x.regs[4] = s)
    (ptr : x.regs[12] = openFileAddr lm j.val) :
    HighCert.ATrackTP w C ParkKeep D J 5 x (FileCall s j x) := by
  have obj := ((record_area j).sub 8 4 (by decide)).mono fun _ => Workspace.input
  have off := ((record_area j).sub 16 8 (by decide)).mono fun _ => Workspace.input
  have room : Inside Workspace (s-8) 8 := st.below 8 (by decide)
  apply HighCert.ATrackTP.atPc pc
  tame_stepP ip2026ba with [Direct.RandomRun.load32X,ptr]
  · exact obj
  tame_stepP ip2026bf with [ptr]
  · exact off
  tame_stepP ip2026c4 with []
  tame_stepP ip2026c9 with []
  refine tameCallP ip2026cc 0x203380 0x2026d1 (by decide) rfl (by decide) rfl ?_ ?_ ?_
  · simpa [View.sp,View.reg,sp] using room
  · intro i hi
    simpa [View.sp,View.reg,sp] using stack_away st i hi
  apply HighCert.ATrackTP.done
  refine ⟨rfl,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  all_goals simp [View.put,View.sp,View.reg,sp,object,offset,buf,ptr]

end Kernel.Proofs.Direct.SlotModel.SysRead

namespace Kernel.Proofs.Direct.SlotModel.SysRead

open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform Kernel.Spec.Guarantees

open Kernel.Spec.Guarantees.Transport

open scoped X86.Machine.Hardware

open Kernel.Proofs.Direct.SlotModel.SysTransition (ParkKeep park_kstack)

set_option autoImplicit false

set_option maxRecDepth 2048

set_option maxHeartbeats 400000

open Kernel.Proofs.Direct.PrepCopy.Pipe (delta countAddr headAddr consumeRam)

local notation "lm" => KernelLinkMap.pinned

variable {w : Kernel.Spec.World.InitialWorld} {C : Prop} {D : Addr → Prop} {J : Addr → UInt8 → Prop}
  {s ret : Addr} {x y : View} {i p : Fin 16} {n : Nat}

theorem buffer_ringTameP (h : Caller s ret x) (st : Stack s)
    (arg : x.regs[7] = proc lm i) (pos : 0 < n) (size : n ≤ 4096)
    (g : Guarded false s ret (delta p) (bump n) 0 x y) :
    HighCert.ATrackTP w C ParkKeep D J (4+(7*n+4)) y
      (fun z => Buffered false i s ret (countAddr p) (bump n) x z ∧
        PrepCopy.Pipe.ReadPost p n y z) := by
  have pc : y.pc = 0x2025fe := g.pc.trans (ite_eq_left rfl)
  refine (PrepCopy.Pipe.readTameP p n pos size pc g.bx g.ptrReg).weaken ?_
  intro z r
  have lo := st.lo
  have addr := st.words_nat
  refine ⟨⟨r.pc,⟨(r.regs 4 (by decide) (by decide)).trans g.sp,
      r.di.trans (g.proc.trans arg),r.si.trans g.va,r.dx,r.cx,?_,fun a ha => r.present a (g.keep a ha)⟩,
    (r.regs 3 (by decide) (by decide)).trans g.bx,r.count,?_⟩,r⟩
  · refine (g.frame.mono ?_).trans (r.frame.mono ?_)
    all_goals intro a ha; unfold stable Window at ha; unfold Window; omega
  · refine UserCopy.Words.frame g.words h.upper (r.frame.mono ?_)
    intro a ha
    unfold Window at ha ⊢
    omega

theorem consume_ringTameP (h : Caller s ret x) (st : Stack s) (pc : y.pc = 0x20264f)
    (sp : y.regs[4] = s) (words : Direct.UserCopy.Words (s+8) ret x y.ram)
    (ptr : y.regs[12] = countAddr p) (bx : y.regs[3] = bump n) :
    HighCert.ATrackTP w C (SysTransition.NonRow ParkKeep) D J 16 y (fun z => Returned s ret (bump n) x z ∧
      z.ram = consumeRam p n y.ram ∧
      Frame (fun q => ¬ Window (headAddr p).toNat 8 q) y.ram z.ram) := by
  refine HighCert.ATrackTP.bind (k := 10) (PrepCopy.Pipe.consumeTameP p n pc bx ptr) ?_
  intro u a
  have saved : Direct.UserCopy.Words (s+8) ret x u.ram := by
    refine UserCopy.Words.frame words h.upper (a.frame.mono ?_)
    intro q hq
    have lo := st.lo
    have addr := st.words_nat
    have fromPipe := PrepCopy.Pipe.head_nat p
    unfold Window at hq ⊢
    omega
  have tail := StackCopy.Local.Kernel.Proofs.Direct.SlotModel.SysRead.return_value h
    ((a.regs 4 (by decide) (by decide)).trans sp) saved
    (StackCopy.Local.Kernel.Proofs.Direct.SlotModel.SysRead.success a.pc)
  refine (HighCert.ATrackTP.ofStack tail fun p hp => park_kstack p hp.1).weaken ?_
  rintro z ⟨back,mem⟩
  rw [a.regs 3 (by decide) (by decide),bx] at back
  exact ⟨back,mem.trans a.ram,by rw [mem]; exact a.frame⟩

end Kernel.Proofs.Direct.SlotModel.SysRead

namespace Kernel.Proofs.Direct.SlotModel.FillSyntaxP

open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform

scoped macro "t_stepP " site:term:max : tactic => `(tactic|
  (refine SlotModel.HighCert.ATrackTP.issue $site ?_ ?_ (fun _ => Kernel.Proofs.Direct.PrepCopy.Pipe.silentOK)
     (SlotModel.StackCopy.tame_auto $site rfl SlotModel.StackCopy.mxField_rfl) (fun _ => ?_)
   case refine_1 => first | rfl | (direct_normalize; done)
   all_goals try direct_normalize))

scoped macro "t_regP " site:term:max " with " "[" facts:term,* "]" : tactic => `(tactic|
  (refine SlotModel.HighCert.ATrackTP.issue $site ?_ ?_ (fun _ => Kernel.Proofs.Direct.PrepCopy.Pipe.silentOK)
     (SlotModel.StackCopy.tame_auto $site rfl SlotModel.StackCopy.mxField_rfl) (fun _ => ?_)
   case refine_1 => first | rfl | (direct_regs [$facts,*]; done)
   all_goals try direct_regs [$facts,*]))

scoped macro "t_byteP " site:term:max " with " "[" facts:term,* "]" : tactic => `(tactic|
  (refine SlotModel.HighCert.ATrackTP.issue $site ?_ ?_ (fun _ => Kernel.Proofs.Direct.PrepCopy.Pipe.silentOK)
     (SlotModel.StackCopy.tame_auto $site rfl SlotModel.StackCopy.mxField_rfl) (fun _ => ?_)
   case refine_1 => first | rfl | (direct_regs [$facts,*]; done)
   all_goals try direct_regs [Form.store8X,Form.store8,Form.read8,Form.rom8,Form.nop2,Form.cmp64,$facts,*]))

scoped macro "t_jccP " site:term:max " to " target:term:max " else " fall:term:max : tactic =>
  `(tactic| (refine Kernel.Proofs.Direct.PrepCopy.Pipe.tameJccP $site (SlotModel.StackCopy.tame_auto $site rfl SlotModel.StackCopy.mxField_rfl) $target $fall (by decide +kernel) (by decide) (by decide) rfl ?_
             all_goals try direct_normalize))

scoped macro "t_storeP " site:term:max " tamed " t:term:max " avoiding " aw:term:max " with " "[" facts:term,* "]" : tactic => `(tactic|
  (refine SlotModel.HighCert.ATrackTP.issue $site ?_ ?_ (fun _ => SlotModel.SysTransition.storeOK $aw) $t (fun _ => ?_)
   case refine_1 => first | rfl | (direct_regs [$facts,*]; done)
   all_goals try direct_regs [Form.push,Form.store8X,Form.store8,Form.read8,Form.rom8,Form.nop2,Form.cmp64,$facts,*]))

end Kernel.Proofs.Direct.SlotModel.FillSyntaxP

namespace Kernel.Proofs.Direct.Fill

open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform

open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution

open scoped X86.Runtime.Syntax X86.Machine.Hardware

open scoped Kernel.Proofs.Direct.SlotModel.FillSyntaxP

set_option autoImplicit false

set_option maxRecDepth 8192

set_option maxHeartbeats 2500000

variable {w : Kernel.Spec.World.InitialWorld} {C : Prop} {K D : Addr → Prop} {J : Addr → UInt8 → Prop}
  {s ret a : Addr} {n i : Nat} {x y z : View}

theorem tameRetToP {m : Nat} {Q : View → Prop} {x : View} {pc : Addr}
    (site : SlotModel.Site pc Direct.Form.ret) (dest : Addr) (low : dest.toNat < 2^30)
    (ip : x.pc = pc) (g : Inside Inputs x.sp 8) (rd : memLoad x.ram x.sp 64 = dest)
    (cont : SlotModel.HighCert.ATrackTP w C K D J m ⟨dest,x.put 4 (x.sp+8),x.flags,x.ram⟩ Q) :
    SlotModel.HighCert.ATrackTP w C K D J (m+1) x Q := by
  refine .issue site ip ⟨g,rd.symm ▸ low⟩ (fun _ => Kernel.Proofs.Direct.PrepCopy.Pipe.silentOK)
    (SlotModel.StackCopy.tame_auto site rfl SlotModel.StackCopy.mxField_rfl) fun _ => ?_
  change SlotModel.HighCert.ATrackTP w C K D J m ⟨memLoad x.ram x.sp 64,x.put 4 (x.sp+8),x.flags,x.ram⟩ Q
  rw [rd]; exact cont

theorem entryTameP (h : Caller s ret a n x)
    (stackW : Inside SlotModel.Workspace (x.regs[4] - 8#64) 8)
    (stackAway : ∀ j, j < 8 → ¬ K (x.regs[4] - 8#64 + BitVec.ofNat 64 j)) :
    SlotModel.HighCert.ATrackTP w C K D J (5+setup n) x (Loop x s a n 0) := by
  have off : x.regs[4] - 8#64 = s := h.saved
  have safe : Inside Workspace (x.regs[4]-8#64) 8 := off.symm ▸ h.low
  have area := h.low
  have form (af : Bool) (u : Addr) : condHolds 4#4 (testSpec af u u) = (u == 0) :=
    Form.test_equal _ _
  by_cases he : n = 0
  · subst n
    change SlotModel.HighCert.ATrackTP w C K D J 5 _ _
    apply SlotModel.HighCert.ATrackTP.atPc h.pc
    t_storeP SlotModel.Fill.ip206ef0 tamed (SlotModel.StackCopy.tame_pc (by decide) SlotModel.StackCopy.mxField_rfl)
      avoiding (fun j hj => by simpa [View.sp,View.reg] using stackAway j hj) with []
    · exact stackW
    t_stepP SlotModel.Fill.ip206ef1
    t_stepP SlotModel.Fill.ip206ef4
    t_regP SlotModel.Fill.ip206ef7 with [off,h.arg,h.len]
    t_jccP SlotModel.Fill.ip206efa to 0x206f0c else 0x206efc
    apply SlotModel.HighCert.ATrackTP.done
    refine ⟨?_,?_,?_,?_,?_,?_,⟨_,rfl⟩,by omega,fun _ => ⟨_,rfl⟩,fun _ hi => by omega,Frame.refl _⟩
    · simp [form,next,bump]
    · simp
    · simp
    · simp [h.len]
    · simp
    · intro j hj keep
      simp at keep
      obtain ⟨ne,_,sp,bp⟩ := keep
      simp [Ne.symm ne,Ne.symm sp,Ne.symm bp]
  · have bound := (h.area he).1
    have ne : bump n ≠ 0 := by
      intro eq
      have t := congrArg BitVec.toNat eq
      rw [bump,addr_nat (by omega)] at t
      change n = 0 at t
      omega
    rw [setup,ite_eq_right he]
    apply SlotModel.HighCert.ATrackTP.atPc h.pc
    t_storeP SlotModel.Fill.ip206ef0 tamed (SlotModel.StackCopy.tame_pc (by decide) SlotModel.StackCopy.mxField_rfl)
      avoiding (fun j hj => by simpa [View.sp,View.reg] using stackAway j hj) with []
    · exact stackW
    t_stepP SlotModel.Fill.ip206ef1
    t_stepP SlotModel.Fill.ip206ef4
    t_regP SlotModel.Fill.ip206ef7 with [off,h.arg,h.len]
    t_jccP SlotModel.Fill.ip206efa to 0x206f0c else 0x206efc
    simp only [form,beq_eq_false_iff_ne.mpr ne,Bool.false_eq_true,ite_false]
    t_stepP SlotModel.Fill.ip206efc
    t_byteP SlotModel.Fill.ip206efe with []
    apply SlotModel.HighCert.ATrackTP.done
    refine ⟨?_,?_,?_,?_,?_,?_,⟨_,rfl⟩,by omega,fun e => False.elim (he e),
      fun _ hi => by omega,Frame.refl _⟩
    · simp [next,Ne.symm he]
    · simp
    · simp [he,bump]
    · simp [h.len]
    · simp
    · intro j hj keep
      simp at keep
      obtain ⟨na,nc,sp,bp⟩ := keep
      simp [Ne.symm na,Ne.symm nc,Ne.symm sp,Ne.symm bp]

theorem cycleTameP (safe : Inside Workspace a n) (hi : i < n)
    (destW : Inside SlotModel.Workspace a n)
    (destAway : ∀ j, j < n → ¬ K (a + bump j))
    (h : Loop x s a n i y) : SlotModel.HighCert.ATrackTP w C K D J 4 y (Loop x s a n (i+1)) := by
  have pc : y.pc = 0x206f00 := h.pc.trans (by simp [next,Nat.ne_of_lt hi])
  have bound := safe.1
  have index : y.regs[1] = bump i := h.index.trans (ite_eq_right (by omega))
  have src := h.regs 6 (by decide) (by decide)
  have write : Inside Workspace (a+bump i) 1 := safe.sub i 1 hi
  apply SlotModel.HighCert.ATrackTP.atPc pc
  t_storeP SlotModel.Fill.ip206f00 tamed (SlotModel.StackCopy.tame_auto SlotModel.Fill.ip206f00 rfl SlotModel.StackCopy.mxField_rfl)
    avoiding (fun j hj => by
      have j0 : j = 0 := by omega
      subst j0
      direct_regs [h.ptr,index,h.len,src,bump_next]
      simpa using destAway i hi) with [h.ptr,index,h.len,src,bump_next]
  · exact destW.sub i 1 hi
  t_regP SlotModel.Fill.ip206f04 with [h.ptr,index,h.len,src,bump_next]
  t_byteP SlotModel.Fill.ip206f07 with [h.ptr,index,h.len,src,bump_next]
  t_jccP SlotModel.Fill.ip206f0a to 0x206f00 else 0x206f0c
  apply SlotModel.HighCert.ATrackTP.done
  obtain ⟨f,eq⟩ := h.flags
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,by omega,?_,?_⟩
  · exact reversed hi (by omega)
  · simp [h.ptr]
  · simp [show n ≠ 0 by omega]
  · simp [h.len]
  · simp [h.sp]
  · intro j hj keep
    have ne : 1 ≠ j := fun e => keep (by simp [e])
    simp [ne]
    exact h.regs j hj keep
  · rw [eq,Form.overwrite]
    exact ⟨_,rfl⟩
  · intro _
    rw [eq,Form.overwrite]
  · exact extend (a := a) (f := fun _ => value x) (i := i) (by omega) h.filled
  · have addr : (a+bump i).toNat = a.toNat + i := addr_sum _ _ (by omega)
    exact Frame.afterWrite _ (a+bump i) (value x).toBitVec h.frame (by omega)
      fun _ out lo up => out (by unfold Window; omega)

theorem restoreTameP (h : Caller s ret a n x) (l : Loop x s a n n z) :
    SlotModel.HighCert.ATrackTP w C K D J 2 z (Post s ret a n x) := by
  have frame : Inside (away a n) s 8 :=
    ⟨h.low.1,h.low.2.1,fun p lo hi => h.stackArea.2.2 p lo (by omega)⟩
  have old : memLoad z.ram s 64 = x.regs[5] := by
    rw [l.frame.load frame,word64_at]
  have tail : Inside (away a n) (s+8) 8 := h.stackArea.sub 8 8 (by decide)
  have get : memLoad z.ram (s+8) 64 = ret := by
    have limit := h.stack.1
    rw [l.frame.load tail,read_past _ _ _ _ _ ?_,h.fetch]
    unfold Separate
    rw [show (s+8).toNat = s.toNat + 8 from addr_sum _ 8 (by omega)]
    omega
  have top : Inside Inputs s 8 := h.low.mono fun _ => .inl
  have second : Inside Inputs (s+8) 8 :=
    (h.stack.sub 8 8 (by decide)).mono fun _ => .inl
  have pc : z.pc = 0x206f0c := l.pc.trans (by simp [next])
  apply SlotModel.HighCert.ATrackTP.atPc pc
  t_stepP SlotModel.Fill.ip206f0c
  · rw [l.sp]; exact top
  refine tameRetToP SlotModel.Fill.ip206f0d ret h.target rfl ?_ ?_ ?_
  · simpa [View.sp,View.reg,l.sp] using second
  · simpa [View.sp,View.reg,l.sp] using get
  apply SlotModel.HighCert.ATrackTP.done
  refine ⟨rfl,?_,?_,?_,?_,fun ne => l.exit (by omega),l.empty,l.filled,?_⟩
  · simp [View.put,View.sp,View.reg,l.sp,BitVec.add_assoc]
  · simp [View.put,l.ptr]
  · simp [View.put,l.index]
  · intro j hj free
    simp at free
    obtain ⟨na,nc,sp⟩ := free
    by_cases bp : j = 5
    · subst j
      simp [View.put,l.sp,old]
    · simp [View.put,Ne.symm sp,Ne.symm bp]
      exact l.regs j hj (by simp [na,nc,sp,bp])
  · refine Frame.trans ?_ (l.frame.mono fun _ hp => hp.1)
    exact Frame.afterWrite _ s x.regs[5] (Frame.refl _) (by have := h.stack.1; omega)
      fun _ hp lo hi => hp.2 ⟨lo,hi⟩

theorem runTameP (h : Caller s ret a n x)
    (stackW : Inside SlotModel.Workspace (x.regs[4] - 8#64) 8)
    (destW : n ≠ 0 → Inside SlotModel.Workspace a n)
    (stackAway : ∀ j, j < 8 → ¬ K (x.regs[4] - 8#64 + BitVec.ofNat 64 j))
    (destAway : ∀ j, j < n → ¬ K (a + bump j)) :
    SlotModel.HighCert.ATrackTP w C K D J (cost n) x (Post s ret a n x) := by
  refine (entryTameP h stackW stackAway).bind fun _ beginLoop => ?_
  refine (?_ : SlotModel.HighCert.ATrackTP w C K D J (4*n) _ _).bind fun _ done => restoreTameP h done
  by_cases he : n = 0
  · subst n; exact .done beginLoop
  exact SlotModel.HighCert.ATrackTP.iterate (Loop x s a n)
    (fun hi l => cycleTameP (h.area he) hi (destW he) destAway l) n (Nat.zero_add n) beginLoop

end Kernel.Proofs.Direct.Fill

namespace Kernel.Proofs.Direct.SlotModel

open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform

set_option autoImplicit false

set_option maxRecDepth 8192

set_option maxHeartbeats 400000

variable {w : Kernel.Spec.World.InitialWorld} {C : Prop} {K D : Addr → Prop} {J : Addr → UInt8 → Prop}
  {s ret a : Addr} {n m : Nat} {x : View} {Q : View → Prop}

theorem Fill.run_keepTameP (h : Fill.Caller s ret a n x)
    (lo : 0x1220000 ≤ s.toNat) (hi : s.toNat + 16 ≤ 0x1240000)
    (dlo : n ≠ 0 → 0x20d210 ≤ a.toNat) (dhi : n ≠ 0 → a.toNat + n ≤ 0x62a9f0)
    (stackAway : ∀ j, j < 8 → ¬ K (x.regs[4] - 8#64 + BitVec.ofNat 64 j))
    (destAway : ∀ j, j < n → ¬ K (a + bump j)) :
    HighCert.ATrackTP w C K D J (Direct.Fill.cost n) x fun y => Direct.Fill.Post s ret a n x y ∧
      ∀ p, (peek x.ram p).isSome → (peek y.ram p).isSome := by
  have hd := h.direct lo hi dlo dhi
  have stackW : Inside SlotModel.Workspace (x.regs[4] - 8#64) 8 := by
    have e : x.regs[4] - 8#64 = s := by
      rw [h.sp]
      exact BitVec.add_sub_cancel s 8
    rw [e]
    simpa [bump] using h.stack.sub 0 8 (by decide)
  exact (Direct.Fill.runTameP hd stackW h.area stackAway destAway).keep

end Kernel.Proofs.Direct.SlotModel

namespace Kernel.Proofs.Direct.SlotModel.SysRead

open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform Kernel.Spec.Guarantees

open Kernel.Spec.Guarantees.Transport

open scoped X86.Machine.Hardware

open Kernel.Spec.Layout

open Kernel.Proofs.Direct.PrepCopy.Pipe (countAddr headAddr consumeRam)

open Kernel.Proofs.Direct.SlotModel.SysTransition (ParkKeep)

set_option autoImplicit false

set_option maxRecDepth 2048

set_option maxHeartbeats 400000

local notation "lm" => KernelLinkMap.pinned

variable {w : Kernel.Spec.World.InitialWorld} {C : Prop} {D : Addr → Prop} {J : Addr → UInt8 → Prop}

variable {s ret v len ptr : Addr} {x y z : View} {i p : Fin 16} {j : Fin 128} {n : Nat}
  {file : Bool}

theorem Buffered.advanceTameP (b : Buffered true i s ret (openFileAddr lm j.val) len x y)
    (h : Caller s ret x) (st : Stack s) (c : CopyPost true x.ram i s x.regs[2] len y z)
    (ok : copyValue x.ram i x.regs[2] len = 0) :
    HighCert.ATrackTP w C ParkKeep D J 11 z (Advanced i j s ret len x) := by
  have pc : z.pc = 0x2026f6 := c.pc.trans (ite_eq_left ok)
  refine (SysTransition.advance_tameP (j := j) h st pc c.sp (b.words_after h st c)
    (c.r12.trans b.ptrReg)).weaken ?_
  rintro u ⟨back,mem⟩
  have addr := Direct.FsRecovery.reference_nat j.isLt
  have field : (openFileAddr lm j.val+16).toNat =
      (openFileAddr lm j.val).toNat+16 := addr_sum _ 16 (by omega)
  have frame := b.outside st c
  have old : memLoad z.ram (openFileAddr lm j.val+16) 64 = offset x.ram j :=
    frame.load (a := openFileAddr lm j.val+16) (n := 64) ⟨by omega,by omega,fun _ _ _ => st.low i (by omega)⟩
  rw [c.bx,b.bx] at back mem
  refine ⟨back,?_,?_⟩
  · rw [mem]
    refine Frame.afterWrite _ _ _ (frame.mono fun _ ha => ha.1) (by omega) ?_
    intro a ha lo hi
    exact ha.2 ⟨lo,hi⟩
  · rw [offset,mem,read_back _ _ _ (by decide) (by decide),old]

theorem Buffered.consumeTameP (b : Buffered false i s ret (countAddr p) (bump n) x y)
    (h : Caller s ret x) (st : Stack s) (c : CopyPost false x.ram i s x.regs[2] (bump n) y z)
    (ok : copyValue x.ram i x.regs[2] (bump n) = 0) :
    HighCert.ATrackTP w C (SysTransition.NonRow ParkKeep) D J 16 z (Piped i p s ret n x) := by
  have pc : z.pc = 0x20264f := c.pc.trans (ite_eq_left ok)
  refine (consume_ringTameP (p := p) (n := n) h st pc c.sp (b.words_after h st c)
    (c.r12.trans b.ptrReg) (c.bx.trans b.bx)).weaken ?_
  rintro u ⟨back,mem,fr⟩
  have frame := b.outside st c
  have headAddrEq := PrepCopy.Pipe.head_nat p
  have countAddrEq := PrepCopy.Pipe.count_nat p
  have head : PrepCopy.Pipe.head z.ram p = PrepCopy.Pipe.head x.ram p :=
    frame.load (a := headAddr p) (n := 32) ⟨by omega,by omega,fun _ _ _ => st.low i (by omega)⟩
  have cnt : PrepCopy.Pipe.count z.ram p = PrepCopy.Pipe.count x.ram p :=
    frame.load (a := countAddr p) (n := 32) ⟨by omega,by omega,fun _ _ _ => st.low i (by omega)⟩
  refine ⟨back,(frame.mono fun _ ha => ha.1).trans (fr.mono fun _ ha => ha.2),?_,?_⟩
  · rw [PrepCopy.Pipe.head,mem,consumeRam,read_past _ _ _ _ _ (by unfold Separate; omega),
      read_back _ _ _ (by decide) (by decide),PrepCopy.Pipe.newHead,head]
    rfl
  · rw [PrepCopy.Pipe.count,mem,consumeRam,read_back _ _ _ (by decide) (by decide),cnt]

end Kernel.Proofs.Direct.SlotModel.SysRead
