import Kernel.Proofs.SysTransitionReadStores
import Kernel.Proofs.PrepCopyPipeRead
import Kernel.Proofs.ProcessRingsKeep

namespace Kernel.Proofs.Direct.PrepCopy.Pipe
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Proofs.Direct.SlotModel.PrepCopyPipe
open Kernel.Proofs.Direct.SlotModel.SysTransition (ParkKeep storeOK)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

macro "tame_regs " "[" facts:term,* "]" : tactic => `(tactic|
  direct_regs [SlotModel.Form.store8X,SlotModel.Form.store8,
     SlotModel.Form.store32,SlotModel.Form.store32X,Form.move,Form.imm32,Form.xor32,
     Form.nop,Form.load32,Form.read8,Form.nop2,Form.cmp64,shortReg,nopMemLen,$facts,*])

variable {C : Prop} {K D : Addr → Prop} {J : Addr → UInt8 → Prop}

theorem silentOK : ∀ p v, (p,v) ∈ ([] : List (Addr × UInt8)) → ¬ K p :=
  fun _ _ h => (List.not_mem_nil h).elim

theorem tameJump {n : Nat} {x : View} {Q : View → Prop} {pc : Addr} {len : Nat}
    {bs : List UInt8} {delta : Addr}
    (site : SlotModel.Site pc (Form.jump len bs delta))
    (tame : SlotModel.StackCopy.Tame pc (Form.jump len bs delta))
    (dest : Addr) (hd : pc + BitVec.ofNat 64 len + delta = dest) (low : dest.toNat < 2^30)
    (ip : x.pc = pc) (cont : SlotModel.HighCert.ATrackT C K D J n {x with pc := dest} Q) :
    SlotModel.HighCert.ATrackT C K D J (n+1) x Q := by
  refine .issue site ip ?_ (fun _ => silentOK) tame fun _ => ?_
  · change (x.pc + BitVec.ofNat 64 len + delta).toNat < 2^30
    rw [ip,hd]; exact low
  · change SlotModel.HighCert.ATrackT C K D J n {x with pc := x.pc + BitVec.ofNat 64 len + delta} Q
    rw [ip,hd]; exact cont

theorem consumeTame (p : Fin 16) (n : Nat) {x : View} (pc : x.pc = 0x20264f)
    (len : x.regs[3] = bump n) (count : x.regs[12] = countAddr p) :
    SlotModel.HighCert.ATrackT C (SlotModel.SysTransition.ParkKeepExcept p.val) D J 6 x
      (ConsumePost p n x) := by
  apply SlotModel.HighCert.ATrackT.atPc pc
  refine SlotModel.HighCert.ATrackT.issue ip20264f rfl ?_ (fun _ => silentOK)
    (SlotModel.StackCopy.tame_auto ip20264f rfl SlotModel.StackCopy.mxField_rfl) (fun _ => ?_)
  · tame_regs [RandomRun.load32X,count,head_back]
    exact (head_inside p).mono fun _ => SlotModel.Workspace.input
  tame_regs [RandomRun.load32X,count,head_back]
  refine SlotModel.HighCert.ATrackT.issue ip202654 rfl ?_ (fun _ => silentOK)
    (SlotModel.StackCopy.tame_auto ip202654 rfl SlotModel.StackCopy.mxField_rfl) (fun _ => ?_)
  · tame_regs [PrepMap.add32,len,narrow,low32]
  tame_regs [PrepMap.add32,len,narrow,low32]
  refine SlotModel.HighCert.ATrackT.issue ip202656 rfl ?_ (fun _ => silentOK)
    (SlotModel.StackCopy.tame_auto ip202656 rfl SlotModel.StackCopy.mxField_rfl) (fun _ => ?_)
  · tame_regs [PrepPci.andEax,and_value,low32]
  tame_regs [PrepPci.andEax,and_value,low32]
  refine SlotModel.HighCert.ATrackT.issue ip20265b rfl ?_ ?_
    (SlotModel.StackCopy.tame_auto ip20265b rfl SlotModel.StackCopy.mxField_rfl) (fun _ => ?_)
  · tame_regs [count,head_back,low32]
    exact head_inside p
  · intro sample
    tame_regs [count,head_back,low32]
    exact storeOK fun i hi => SlotModel.SysTransition.ParkKeepExcept.not_head p (by omega)
  tame_regs [count,head_back,low32]
  refine SlotModel.HighCert.ATrackT.issue ip202660 rfl ?_ ?_
    (SlotModel.StackCopy.tame_auto ip202660 rfl SlotModel.StackCopy.mxField_rfl) (fun _ => ?_)
  · tame_regs [subMem32,count,len,narrow]
    exact count_inside p
  · intro sample
    tame_regs [subMem32,count,len,narrow]
    exact storeOK fun i hi => SlotModel.SysTransition.ParkKeepExcept.not_count p (by omega)
  tame_regs [subMem32,count,len,narrow]
  refine tameJump ip202664 (SlotModel.StackCopy.tame_auto ip202664 rfl SlotModel.StackCopy.mxField_rfl) 0x2026fb
    (by decide +kernel) (by decide) rfl (.done ?_)
  have sep := headerSep p
  have rd (v : BitVec 32) := read_past x.ram (headAddr p) v (countAddr p) 32 sep
  rw [rd]
  refine ⟨rfl,?_,rfl,consume_frame _ _ _,fun q hq =>
    memStore_isSome _ _ _ _ (memStore_isSome _ _ _ _ hq)⟩
  intro j hj keep
  have ne : 0 ≠ j := fun h => keep (by simp [h])
  simp [ne]

theorem tameJcc {n : Nat} {x : View} {Q : View → Prop} {pc : Addr} {c : BitVec 4} {d : BitVec 8}
    (site : SlotModel.Site pc (Form.jcc c d)) (tame : SlotModel.StackCopy.Tame pc (Form.jcc c d))
    (target fall : Addr) (hd : pc+2+d.signExtend 64 = target) (hf : pc+2 = fall)
    (low : target.toNat < 2^30) (ip : x.pc = pc)
    (cont : SlotModel.HighCert.ATrackT C K D J n
      {x with pc := if condHolds c (StatusFlags.ofRFLAGS x.flags) then target else fall} Q) :
    SlotModel.HighCert.ATrackT C K D J (n+1) x Q := by
  refine .issue site ip ?_ (fun _ => silentOK) tame fun _ => ?_
  · change _ → (x.pc + 2 + d.signExtend 64).toNat < 2^30
    rw [ip,hd]; exact fun _ => low
  · change SlotModel.HighCert.ATrackT C K D J n
      {x with pc := if condHolds c (StatusFlags.ofRFLAGS x.flags) then (x.pc + 2 + d.signExtend 64) else (x.pc+2)} Q
    rw [ip,hd,hf]; exact cont

variable {p : Fin 16} {n k : Nat} {x y : View}

theorem readEntryTame (pos : 0 < n) (pc : x.pc = 0x2025fe) (pipe : x.regs[13] = delta p) :
    SlotModel.HighCert.ATrackT C ParkKeep D J 4 x (Reading p n x 0) := by
  apply SlotModel.HighCert.ATrackT.atPc pc
  refine SlotModel.HighCert.ATrackT.issue ip2025fe rfl ?_ (fun _ => silentOK)
    (SlotModel.StackCopy.tame_auto ip2025fe rfl SlotModel.StackCopy.mxField_rfl) (fun _ => ?_)
  · tame_regs [pipe,count_delta]
  tame_regs [pipe,count_delta]
  refine SlotModel.HighCert.ATrackT.issue ip202605 rfl ?_ (fun _ => silentOK)
    (SlotModel.StackCopy.tame_auto ip202605 rfl SlotModel.StackCopy.mxField_rfl) (fun _ => ?_)
  · tame_regs [RandomRun.load32X,pipe,head_delta]
    exact (head_inside p).mono fun _ => SlotModel.Workspace.input
  tame_regs [RandomRun.load32X,pipe,head_delta]
  refine SlotModel.HighCert.ATrackT.issue ip20260c rfl ?_ (fun _ => silentOK)
    (SlotModel.StackCopy.tame_auto ip20260c rfl SlotModel.StackCopy.mxField_rfl) (fun _ => ?_)
  · tame_regs []
  tame_regs []
  refine SlotModel.HighCert.ATrackT.issue ip20260e rfl ?_ (fun _ => silentOK)
    (SlotModel.StackCopy.tame_auto ip20260e rfl SlotModel.StackCopy.mxField_rfl) (fun _ => ?_)
  · tame_regs []
  tame_regs []
  apply SlotModel.HighCert.ATrackT.done
  refine ⟨?_,?_,?_,?_,?_,Transfer.start⟩
  · simp [next,Ne.symm (Nat.ne_of_gt pos)]
  · simp [head]
  · simp [bump]
  · simp
  · intro j hj keep
    simp at keep
    obtain ⟨a,b,_,d⟩ := keep
    simp [Ne.symm a,Ne.symm b,Ne.symm d]

theorem scratch_away {i : Nat} (hi : i < 4096) (j : Nat) (hj : j < 1) :
    ¬ ParkKeep (scratch i + BitVec.ofNat 64 j) := by
  have e1 : (scratch i).toNat = 0x629980 + i := by
    unfold scratch
    exact buf_nat hi
  have e2 := addr_sum (scratch i) j (by omega)
  exact SlotModel.SysTransition.ParkKeep.not_buffer (by omega) (by omega)

theorem readStepTame (size : n ≤ 4096) (len : x.regs[3] = bump n)
    (pipe : x.regs[13] = delta p) (lt : k < n) (h : Reading p n x k y) :
    SlotModel.HighCert.ATrackT C ParkKeep D J 7 y (Reading p n x (k+1)) := by
  have pc : y.pc = 0x202610 := h.pc.trans (by simp [next, Nat.ne_of_lt lt])
  have r13 := (h.regs 13 (by decide) (by decide)).trans pipe
  have rbx := (h.regs 3 (by decide) (by decide)).trans len
  have hi : k < 4096 := Nat.lt_of_lt_of_le lt size
  apply SlotModel.HighCert.ATrackT.atPc pc
  refine SlotModel.HighCert.ATrackT.issue ip202610 rfl ?_ (fun _ => silentOK)
    (SlotModel.StackCopy.tame_auto ip202610 rfl SlotModel.StackCopy.mxField_rfl) (fun _ => ?_)
  · tame_regs [PrepMap.lea32,leaSpec,h.ax,h.cx]
  tame_regs [PrepMap.lea32,leaSpec,h.ax,h.cx]
  refine SlotModel.HighCert.ATrackT.issue ip202613 rfl ?_ (fun _ => silentOK)
    (SlotModel.StackCopy.tame_auto ip202613 rfl SlotModel.StackCopy.mxField_rfl) (fun _ => ?_)
  · tame_regs [PrepMemory.andImm32,and_value,low32]
  tame_regs [PrepMemory.andImm32,and_value,low32]
  refine SlotModel.HighCert.ATrackT.issue ip202619 rfl ?_ (fun _ => silentOK)
    (SlotModel.StackCopy.tame_auto ip202619 rfl SlotModel.StackCopy.mxField_rfl) (fun _ => ?_)
  · tame_regs [read8X,r13]
    rw [ring_address]
    exact (ring_inside p (head x.ram p) k).mono fun _ => SlotModel.Workspace.input
  tame_regs [read8X,r13]
  rw [ring_address]
  refine SlotModel.HighCert.ATrackT.issue ip202622 rfl ?_ ?_
    (SlotModel.StackCopy.tame_auto ip202622 rfl SlotModel.StackCopy.mxField_rfl) (fun _ => ?_)
  · tame_regs [h.cx,scratch_ea]
    exact buf_inside hi
  · intro sample
    tame_regs [h.cx,scratch_ea]
    exact SlotModel.SysTransition.storeOK (scratch_away hi)
  tame_regs [h.cx,scratch_ea]
  refine SlotModel.HighCert.ATrackT.issue ip202628 rfl ?_ (fun _ => silentOK)
    (SlotModel.StackCopy.tame_auto ip202628 rfl SlotModel.StackCopy.mxField_rfl) (fun _ => ?_)
  · tame_regs [h.cx,bump_next]
  tame_regs [h.cx,bump_next]
  refine SlotModel.HighCert.ATrackT.issue ip20262b rfl ?_ (fun _ => silentOK)
    (SlotModel.StackCopy.tame_auto ip20262b rfl SlotModel.StackCopy.mxField_rfl) (fun _ => ?_)
  · tame_regs [rbx,bump_next]
  tame_regs [rbx,bump_next]
  refine tameJcc ip20262e (SlotModel.StackCopy.tame_auto ip20262e rfl SlotModel.StackCopy.mxField_rfl)
    0x202610 0x202630 (by decide +kernel) rfl (by decide) rfl ?_
  direct_normalize
  apply SlotModel.HighCert.ATrackT.done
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

theorem readFinishTame (size : n ≤ 4096) (len : x.regs[3] = bump n)
    (h : Reading p n x n y) :
    SlotModel.HighCert.ATrackT C ParkKeep D J 4 y (ReadPost p n x) := by
  have pc : y.pc = 0x202630 := h.pc.trans (by simp [next])
  have rbx := (h.regs 3 (by decide) (by decide)).trans len
  apply SlotModel.HighCert.ATrackT.atPc pc
  refine SlotModel.HighCert.ATrackT.issue ip202630 rfl ?_ (fun _ => silentOK)
    (SlotModel.StackCopy.tame_auto ip202630 rfl SlotModel.StackCopy.mxField_rfl) (fun _ => ?_)
  · tame_regs []
  tame_regs []
  refine SlotModel.HighCert.ATrackT.issue ip202635 rfl ?_ (fun _ => silentOK)
    (SlotModel.StackCopy.tame_auto ip202635 rfl SlotModel.StackCopy.mxField_rfl) (fun _ => ?_)
  · tame_regs []
  tame_regs []
  refine SlotModel.HighCert.ATrackT.issue ip202638 rfl ?_ (fun _ => silentOK)
    (SlotModel.StackCopy.tame_auto ip202638 rfl SlotModel.StackCopy.mxField_rfl) (fun _ => ?_)
  · tame_regs []
  tame_regs []
  refine SlotModel.HighCert.ATrackT.issue ip20263b rfl ?_ (fun _ => silentOK)
    (SlotModel.StackCopy.tame_auto ip20263b rfl SlotModel.StackCopy.mxField_rfl) (fun _ => ?_)
  · tame_regs [rbx]
  tame_regs [rbx]
  apply SlotModel.HighCert.ATrackT.done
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

theorem readTame (p : Fin 16) (n : Nat) {x : View} (pos : 0 < n) (size : n ≤ 4096)
    (pc : x.pc = 0x2025fe) (len : x.regs[3] = bump n) (pipe : x.regs[13] = delta p) :
    SlotModel.HighCert.ATrackT C ParkKeep D J (4+(7*n+4)) x (ReadPost p n x) := by
  refine (readEntryTame pos pc pipe).bind fun y entry => ?_
  exact (SlotModel.HighCert.ATrackT.iterate (Reading p n x) (readStepTame size len pipe) n
    (Nat.zero_add _) entry).bind fun _ h => readFinishTame size len h

end Kernel.Proofs.Direct.PrepCopy.Pipe
