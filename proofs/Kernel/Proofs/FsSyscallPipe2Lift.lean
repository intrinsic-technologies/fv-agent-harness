import Kernel.Proofs.FsRunCountLoop
import Kernel.Proofs.FsRunSeek
import Kernel.Proofs.FsRunCreateStack
import Kernel.Proofs.WordCompareInline
import Kernel.Proofs.RegistryPCJournalRule
import Kernel.Proofs.UserCopyRunSlotLeaf

namespace Kernel.Proofs.Direct.SlotModel
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
slot_rule FsRun.adc32_ok
slot_rule FsRun.ip2023d7
slot_rule FsRun.adc_value
slot_rule FsRun.count_step
slot_rule FsRun.Count.ip2023e0
slot_rule FsRun.Count.ip2023e7
slot_rule FsRun.Count.ip2023ea
slot_rule FsRun.Count.ip202518
slot_rule FsRun.Count.ip2023c0
slot_rule FsRun.Count.ip2023c2
slot_rule FsRun.Count.ip2023c9
slot_rule FsRun.Count.ip2023da
slot_rule FsRun.Count.ip2023de
slot_rule FsRun.Count.address
slot_rule FsRun.Count.advance
slot_rule FsRun.Count.branch
slot_rule FsRun.Count.entry
slot_rule FsRun.Count.finish
slot_rule FsRun.Count.accumulate
slot_rule FsRun.free_bound
slot_rule FsRun.Rows.remaining
slot_rule FsRun.BootPipes.enough
slot_rule FsRun.Rows.first
slot_rule FsRun.BootPipes.first
slot_rule FsRun.BootPipes.search
slot_rule FsRun.Count.space_branch
slot_rule FsRun.Count.space
slot_rule FsRun.Count.Space.reject
slot_rule FsRun.Count.ip2023d0
slot_rule FsRun.Count.cycle
slot_rule FsRun.Count.scan
slot_rule FsRun.Count.run
slot_rule FsRun.Count.exhausted
slot_rule FsRun.Count.boot
slot_rule FsRun.Create.ip2023f0
slot_rule FsRun.Create.ip2023f1
slot_rule FsRun.Create.ip2023f4
slot_rule FsRun.Create.ip2023f6
slot_rule FsRun.Create.ip2023f8
slot_rule FsRun.Create.ip2023f9
slot_rule FsRun.Create.ip202403
slot_rule FsRun.Create.ip20240d
slot_rule FsRun.Create.ip20241a
slot_rule FsRun.Create.ip20241c
slot_rule FsRun.Create.ip202423
slot_rule FsRun.Create.ip202425
slot_rule FsRun.Create.ip202428
slot_rule FsRun.Create.ip20242e
slot_rule FsRun.Create.ip202431
slot_rule FsRun.Create.ip202435
slot_rule FsRun.Create.ip20243b
slot_rule FsRun.Create.ip202442
slot_rule FsRun.Create.ip202449
slot_rule FsRun.Create.ip20244c
slot_rule FsRun.Create.ip20244e
slot_rule FsRun.Create.ip202455
slot_rule FsRun.Create.ip20245b
slot_rule FsRun.Create.ip202462
slot_rule FsRun.Create.ip20246d
slot_rule FsRun.Create.ip202476
slot_rule FsRun.Create.ip202480
slot_rule FsRun.Create.ip202483
slot_rule FsRun.Create.ip202486
slot_rule FsRun.Create.ip202488
slot_rule FsRun.Create.ip20248b
slot_rule FsRun.Create.ip20248f
slot_rule FsRun.Create.ip202497
slot_rule FsRun.Create.ip20249f
slot_rule FsRun.Create.ip2024a2
slot_rule FsRun.Create.ip2024a5
slot_rule FsRun.Create.ip2024a7
slot_rule FsRun.Create.ip2024aa
slot_rule FsRun.Create.ip2024ae
slot_rule FsRun.Create.ip2024b5
slot_rule FsRun.Create.ip2024b7
slot_rule FsRun.Create.ip2024be
slot_rule FsRun.Create.ip2024c0
slot_rule FsRun.Create.ip2024c9
slot_rule FsRun.Create.ip2024d0
slot_rule FsRun.Create.ip2024d3
slot_rule FsRun.Create.ip2024d6
slot_rule FsRun.Create.ip2024d8
slot_rule FsRun.Create.ip2024db
slot_rule FsRun.Create.ip2024df
slot_rule FsRun.Create.ip2024e7
slot_rule FsRun.Create.ip2024ef
slot_rule FsRun.Create.ip2024f2
slot_rule FsRun.Create.ip2024f5
slot_rule FsRun.Create.ip2024fb
slot_rule FsRun.Create.ip2024fe
slot_rule FsRun.Create.ip202502
slot_rule FsRun.Create.ip202509
slot_rule FsRun.Create.ip20250b
slot_rule FsRun.Create.ip202510
slot_rule FsRun.Create.ip202512
slot_rule FsRun.Create.ip202513
slot_rule FsRun.Create.ip202515
slot_rule FsRun.Create.ip202517
slot_rule FsRun.Create.ip202417
slot_rule FsRun.Create.ip202473
slot_rule FsRun.Create.ip2024c6
slot_rule FsRun.Create.scale_pipe
slot_rule FsRun.Create.pipe_address
slot_rule FsRun.Create.test32_branch
slot_rule FsRun.Create.probe
slot_rule FsRun.Create.next_pipe
slot_rule FsRun.Create.miss
slot_rule FsRun.Create.skip_busy
slot_rule FsRun.Create.pipe_found
slot_rule FsRun.Create.boot_pipe_found
slot_rule FsRun.Create.no_pipe
slot_rule FsRun.Create.file_next
slot_rule FsRun.Create.busy_test
slot_rule FsRun.Create.check_file
slot_rule FsRun.Create.past_file
slot_rule FsRun.Create.seek_file
slot_rule FsRun.Create.boot_seek
slot_rule FsRun.Create.enter
slot_rule FsRun.Create.saved_frame
slot_rule FsRun.Create.saved_words
slot_rule FsRun.Create.Words.frame
end Kernel.Proofs.Direct.SlotModel

namespace Kernel.Proofs.Direct.SlotModel.FsRun.Create
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1000000

theorem restore {s ret : Addr} {x y : View} (pc : y.pc = 0x202512) (sp : y.regs[4] = s)
    (stack : Inside Workspace s 40) (low : ret.toNat < 2^30)
    (words : Direct.FsRun.Create.Words s ret x y.ram) :
    Cert 5 y (Direct.FsRun.Create.Returned s ret x y) := by
  have area : Inside Inputs s 40 := stack.mono fun _ => Workspace.input
  apply Cert.atPc pc
  slot_step ip202512 with [BitVec.add_assoc]
  · simpa [sp] using area.sub 0 8 (by decide)
  slot_step ip202513 with [sp,BitVec.add_assoc]
  · exact area.sub 8 8 (by decide)
  slot_step ip202515 with [BitVec.add_assoc]
  · exact area.sub 16 8 (by decide)
  slot_step ip202517 with [BitVec.add_assoc]
  · exact area.sub 24 8 (by decide)
  refine Cert.retTo Count.ip202518 ret low rfl ?_ ?_ ?_
  · simpa [View.sp,View.reg] using area.sub 32 8 (by decide)
  · simpa [View.sp,View.reg] using words.target
  apply Cert.done
  refine ⟨rfl,?_,?_,?_,?_,?_,?_,rfl⟩
  · simp [View.put,View.sp,View.reg,BitVec.add_assoc]
  · simpa [View.put] using words.bx
  · simpa [View.put] using words.bp
  · simpa [View.put] using words.r14
  · simpa [View.put] using words.r15
  · intro j hj free
    simp at free
    obtain ⟨a,b,c,d,e⟩ := free
    simp [View.put,Ne.symm a,Ne.symm b,Ne.symm c,Ne.symm d,Ne.symm e]

end Kernel.Proofs.Direct.SlotModel.FsRun.Create

namespace Kernel.Proofs.Direct.SlotModel.WordCompare.Alloc.Inline.Pipe2
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Guarantees
open Kernel.Proofs.KernelObjects.FdPipe
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1000000

variable {x : View} {p : Fin 16} {i : Nat}

theorem seekWith (s : Layout)
    (probe : ∀ {x : View} {p : Fin 16} {i : Nat}, i < 32 → x.pc = s.start →
      x.regs[s.arg.val] = procAddr p → x.regs[s.idx.val] = bump i →
      Cert 2 x (fun y => y.pc = (if memLoad x.ram (cell p i) 16 = 0 then s.hit else s.inc) ∧
        y.regs = x.regs ∧ y.ram = x.ram))
    (next : ∀ {x : View} {i : Nat}, i < 32 → x.pc = s.inc → x.regs[s.idx.val] = bump i →
      Cert 3 x (fun y => y.pc = s.pc (i+1) ∧
        y.regs = Vector.set x.regs s.idx.val (bump (i+1)) ∧ y.ram = x.ram))
    (k : Nat) (count : i+k = 32) (ip : x.pc = s.pc i)
    (arg : x.regs[s.arg.val] = procAddr p) (idx : x.regs[s.idx.val] = bump i) :
    Cert (work x.ram p i k) x (Exit s x (firstFree x.ram (procAddr p) i k)) := by
  induction k generalizing i x with
  | zero =>
    have last : i = 32 := count
    exact .done ⟨.inl ⟨ip.trans (ite_eq_left last),rfl⟩,.refl _ _,rfl⟩
  | succ k ih =>
    have hi : i < 32 := by omega
    have test := probe hi (ip.trans (ite_eq_right (Nat.ne_of_lt hi))) arg idx
    rw [work,firstFree]
    change Cert (if memLoad x.ram (cell p i) 16 = 0 then 2 else 5 + work x.ram p (i+1) k)
      x (Exit s x (if memLoad x.ram (cell p i) 16 = 0 then bump i else
        firstFree x.ram (procAddr p) (i+1) k))
    by_cases hit : memLoad x.ram (cell p i) 16 = 0
    · rw [ite_eq_left hit,ite_eq_left hit]
      refine test.weaken ?_
      rintro y ⟨yp,yr,ym⟩
      rw [ite_eq_left hit] at yp
      exact ⟨.inr ⟨yp,by rw [yr,idx],notFull hi⟩,by rw [yr]; exact .refl _ _,ym⟩
    · rw [ite_eq_right hit,ite_eq_right hit]
      refine (test.bind (m := 3) (R := fun z => z.pc = s.pc (i+1) ∧
        z.regs = Vector.set x.regs s.idx.val (bump (i+1)) ∧ z.ram = x.ram) ?_).bind ?_
      · rintro y ⟨yp,yr,ym⟩
        rw [ite_eq_right hit] at yp
        simpa only [yr,ym] using next hi yp (by rw [yr,idx])
      · rintro z ⟨zp,zr,zm⟩
        have step := ih (x := z) (i := i+1) (by omega) zp
          (by simp [zr,s.distinct,arg]) (by simp [zr])
        rw [zm] at step
        refine step.weaken ?_
        intro u h
        refine ⟨h.path,?_,h.ram.trans zm⟩
        intro j hj free
        have ne : s.idx.val ≠ j := fun e => free (by simp [e])
        simpa [zr,ne] using h.regs j hj free

theorem probeFirst : ∀ {x : View} {p : Fin 16} {i : Nat}, i < 32 → x.pc = first.start →
    x.regs[first.arg.val] = procAddr p → x.regs[first.idx.val] = bump i →
    Cert 2 x (fun y => y.pc = (if memLoad x.ram (cell p i) 16 = 0 then first.hit else first.inc) ∧
      y.regs = x.regs ∧ y.ram = x.ram) := by
  intro x p i hi ip arg idx
  change x.regs[14] = procAddr p at arg
  change x.regs[0] = bump i at idx
  apply Cert.atPc ip
  refine .issue ip202d20 rfl ?_ fun _ => ?_
  · change Inside Inputs (slotAddr x.regs[14] x.regs[0]) 2
    rw [arg,idx]
    exact inTable p hi
  · change Cert 1 ⟨0x202d2a,x.regs,(cmpSpec (memLoad x.ram (slotAddr x.regs[14] x.regs[0]) 16)
      0).store x.flags,x.ram⟩ _
    rw [arg,idx]
    refine Cert.jcc ip202d2a 0x202d3c 0x202d2c (by decide) rfl (by decide) rfl ?_
    refine .done ⟨?_,rfl,rfl⟩
    simp only [StatusFlags.ofRFLAGS_store,condHolds_4,cmpSpec_ZF,beq_iff_eq,cell]
    rfl

theorem probeSecond : ∀ {x : View} {p : Fin 16} {i : Nat}, i < 32 → x.pc = second.start →
    x.regs[second.arg.val] = procAddr p → x.regs[second.idx.val] = bump i →
    Cert 2 x (fun y => y.pc = (if memLoad x.ram (cell p i) 16 = 0 then second.hit else second.inc) ∧
      y.regs = x.regs ∧ y.ram = x.ram) := by
  intro x p i hi ip arg idx
  change x.regs[14] = procAddr p at arg
  change x.regs[1] = bump i at idx
  apply Cert.atPc ip
  refine .issue ip202d60 rfl ?_ fun _ => ?_
  · change Inside Inputs (slotAddr x.regs[14] x.regs[1]) 2
    rw [arg,idx]
    exact inTable p hi
  · change Cert 1 ⟨0x202d6a,x.regs,(cmpSpec (memLoad x.ram (slotAddr x.regs[14] x.regs[1]) 16)
      0).store x.flags,x.ram⟩ _
    rw [arg,idx]
    refine Cert.jcc ip202d6a 0x202d76 0x202d6c (by decide) rfl (by decide) rfl ?_
    refine .done ⟨?_,rfl,rfl⟩
    simp only [StatusFlags.ofRFLAGS_store,condHolds_4,cmpSpec_ZF,beq_iff_eq,cell]
    rfl

theorem nextFirst : ∀ {x : View} {i : Nat}, i < 32 → x.pc = first.inc →
    x.regs[first.idx.val] = bump i →
    Cert 3 x (fun y => y.pc = first.pc (i+1) ∧
      y.regs = Vector.set x.regs first.idx.val (bump (i+1)) ∧ y.ram = x.ram) := by
  intro x i hi ip idx
  change x.regs[0] = bump i at idx
  apply Cert.atPc ip
  refine .issue ip202d2c rfl trivial fun _ => ?_
  refine .issue ip202d2f rfl trivial fun _ => ?_
  let v := Vector.set x.regs 0 (x.regs[0]+1)
  change Cert 1 ⟨0x202d33,v,(cmpSpec v[0] 32).store
    ((incSpec (StatusFlags.ofRFLAGS x.flags) x.regs[0]).2.store x.flags),x.ram⟩ _
  unfold v
  have up : bump i + 1 = bump (i+1) := bump_next i
  rw [Vector.getElem_set_self,idx,up]
  refine Cert.jcc ip202d33 0x202d20 0x202d35 (by decide +kernel) rfl (by decide) rfl ?_
  exact .done ⟨back64 hi _ _ _,rfl,rfl⟩

theorem nextSecond : ∀ {x : View} {i : Nat}, i < 32 → x.pc = second.inc →
    x.regs[second.idx.val] = bump i →
    Cert 3 x (fun y => y.pc = second.pc (i+1) ∧
      y.regs = Vector.set x.regs second.idx.val (bump (i+1)) ∧ y.ram = x.ram) := by
  intro x i hi ip idx
  change x.regs[1] = bump i at idx
  apply Cert.atPc ip
  refine .issue ip202d6c rfl trivial fun _ => ?_
  refine .issue ip202d6f rfl trivial fun _ => ?_
  let v := Vector.set x.regs 1 (x.regs[1]+1)
  change Cert 1 ⟨0x202d72,v,(cmpSpec (v[1].setWidth 32) 32).store
    ((incSpec (StatusFlags.ofRFLAGS x.flags) x.regs[1]).2.store x.flags),x.ram⟩ _
  unfold v
  have up : bump i + 1 = bump (i+1) := bump_next i
  rw [Vector.getElem_set_self,idx,up]
  refine Cert.jcc ip202d72 0x202d60 0x202d74 (by decide +kernel) rfl (by decide) rfl ?_
  exact .done ⟨back32 hi _ _ _,rfl,rfl⟩

theorem scanFirst (p : Fin 16) (pc : x.pc = 0x202d20)
    (arg : x.regs[14] = procAddr p) (idx : x.regs[0] = 0) :
    Cert (firstCost x.ram p) x (Result 0x202d3c 0 [0] x (value x.ram p 0)) := by
  have loop := seekWith first probeFirst nextFirst (x := x) (p := p) (i := 0) 32 rfl pc arg idx
  exact loop.bind (m := if value x.ram p 0 = -24 then 1 else 0) fun _ h => finishFirst h

theorem scanSecond (p : Fin 16) (hi : i < 32) (pc : x.pc = 0x202d60)
    (arg : x.regs[14] = procAddr p) (idx : x.regs[1] = bump i) (seed : x.regs[12] = -24) :
    Cert (secondCost x.ram p i) x (Result 0x202d79 12 [1,12] x (value x.ram p i)) := by
  have ip : x.pc = second.pc i := by rw [Layout.pc,ite_eq_right (Nat.ne_of_lt hi)]; exact pc
  have loop := seekWith second probeSecond nextSecond (x := x) (p := p) (i := i) (32-i)
    (by omega) ip arg idx
  exact loop.bind (m := 1) fun _ h => finishSecond h seed

end Kernel.Proofs.Direct.SlotModel.WordCompare.Alloc.Inline.Pipe2

namespace Kernel.Proofs.Registry.PC.Journal
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
registry_journal SlotModel.FsRun.Count.run
registry_journal SlotModel.FsRun.Count.exhausted
registry_journal SlotModel.FsRun.Create.pipe_found
registry_journal SlotModel.FsRun.Create.no_pipe
registry_journal SlotModel.FsRun.Create.seek_file
registry_journal SlotModel.FsRun.Create.restore
registry_journal SlotModel.WordCompare.Alloc.Inline.Pipe2.scanFirst
registry_journal SlotModel.WordCompare.Alloc.Inline.Pipe2.scanSecond
end Kernel.Proofs.Registry.PC.Journal
