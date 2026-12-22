import Kernel.Proofs.ProcRecoveryColdRead

namespace Kernel.Proofs.Direct.ProcRecovery.Cold
open X86 X86.Machine X86Proofs Kernel.Proofs.KernelObjects.ElfLoader NicExec LoaderBoundary.Direction
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

elf_guard Scan.dispatch

namespace Scan
open Kernel.Proofs.Direct.ProcRecovery.Scan
variable {s src info entry ret last : Addr} {x y z w : View} {n : BitVec 16} {i : Nat}
  {m : Ram} {a b : Acc}

theorem mark (cold : Inside Workspace.cold s 160) (c : Loaded s src info i x y)
    (l : ProcRecovery.Scan.Fixed s src entry n y.ram) (v : ProcRecovery.Scan.Values s a y.ram) :
    GuardCert 10 y (ProcRecovery.Scan.Marked s (Check.endVal x.ram (phAt i)) (a.update entry x.ram i) y) := by
  have stack : Inside Workspace s 160 := cold.mono fun _ hp => hp.1
  have st : Inside Inputs s 160 := stack.mono fun _ => .inl
  have top : memLoad y.ram (s+48#64) 64 = Check.endVal x.ram (phAt i) := c.last
  have point : memLoad y.ram (s+72#64) 64 = entry := l.point
  have seen : memLoad y.ram (s+88#64) 64 = flag a.found := v.found
  apply GuardCert.atPc c.pc
  journal_wide_step ip2060e0 with []
  · simp [c.bp,BitVec.add_assoc]; exact st.sub 48 8 (by decide)
  journal_wide_step ip2060e4 with []
  · simp [c.bp,BitVec.add_assoc]; exact st.sub 72 8 (by decide)
  journal_byte_step ip2060e8 with [c.bp,BitVec.add_assoc,top,point]
  journal_wide_step ip2060eb with []
  · simp [c.bp,BitVec.add_assoc]; exact st.sub 88 8 (by decide)
  journal_reg_step ip2060ef with [c.bp,BitVec.add_assoc,seen]
  journal_extra_step ip2060f1 with []
  journal_reg_step ip2060f7 with [PrepMap.cmov32X]
  journal_byte_step ip2060fb with [c.va]
  journal_reg_step ip2060fe with [PrepMap.cmov32]
  refine Cold.store ip206101 rfl ?_ (fun _ => ?_) (fun _ => ?_)
  all_goals try direct_wide
  · simp [c.bp,BitVec.add_assoc]; exact stack.sub 88 8 (by decide)
  · simp [c.bp,BitVec.add_assoc]; exact cold.sub 88 8 (by decide)
  apply GuardCert.done
  refine ⟨rfl,?_,?_,?_⟩
  · simp
  · intro j hj keep
    simp at keep
    obtain ⟨b,d,e,f,g⟩ := keep
    simp [Ne.symm b,Ne.symm d,Ne.symm e,Ne.symm f,Ne.symm g]
  · have eq := cover_value a.found entry (phVa x.ram (phAt i)) (Check.endVal x.ram (phAt i))
    simp [cmovSpec] at eq
    simp [marked,Acc.update,c.bp,BitVec.add_assoc,eq]

theorem storeTotals {old : Addr} {count : Nat} (cold : Inside Workspace.cold s 160)
    (pc : x.pc = 0x206105) (bp : x.regs[5] = s+144)
    (high : memLoad x.ram (s+80#64) 64 = old) (top : x.regs[1] = last)
    (inc : memLoad (memStore x.ram (s+80#64) (higher old last)) (s+96#64) 32 + 1#32 =
      BitVec.ofNat 32 count) :
    GuardCert 6 x (Stored s (higher old last) count x) := by
  have stack : Inside Workspace s 160 := cold.mono fun _ hp => hp.1
  have st : Inside Inputs s 160 := stack.mono fun _ => .inl
  have pick := higher_value old last
  simp [cmovSpec] at pick
  apply GuardCert.atPc pc
  journal_wide_step ip206105 with []
  · simp [bp,BitVec.add_assoc]; exact st.sub 80 8 (by decide)
  journal_byte_step ip206109 with [bp,BitVec.add_assoc,high,top]
  journal_reg_step ip20610c with [top,pick]
  refine Cold.store ip206110 rfl ?_ (fun _ => ?_) (fun _ => ?_)
  all_goals try direct_wide
  · simp [bp,BitVec.add_assoc]; exact stack.sub 80 8 (by decide)
  · simp [bp,BitVec.add_assoc]; exact cold.sub 80 8 (by decide)
  refine Cold.store ip206114 rfl ?_ (fun _ => ?_) (fun _ => ?_)
  all_goals try direct_regs [FsRecovery.Fork.incMem32,bp,BitVec.add_assoc]
  · exact stack.sub 96 4 (by decide)
  · exact cold.sub 96 4 (by decide)
  journal_direct_step ip206117 with []
  apply GuardCert.done
  refine ⟨rfl,?_,?_,?_⟩
  · simp [Form.xor_self]
  · intro j hj keep
    simp at keep
    simp [Ne.symm keep.1,Ne.symm keep.2]
  · simp [inc]

theorem finishMark (cold : Inside Workspace.cold s 160) (c : Waiting s src info i x)
    (v : ProcRecovery.Scan.Values s a x.ram)
    (r : ProcRecovery.Scan.Marked s (Check.endVal m (phAt i)) (a.update entry m i) x y) :
    GuardCert 6 y (Folded s src info i (a.update entry m i) x) := by
  have stack : Inside Workspace s 160 := cold.mono fun _ hp => hp.1
  have bp := (r.regs 5 (by decide) (by decide)).trans c.bp
  have run := Cold.Scan.storeTotals (count := a.loads+1) cold r.pc bp (r.high stack v) r.top (r.inc stack v)
  refine run.weaken fun z out => ?_
  have mem : z.ram = recorded s (a.update entry m i) x.ram := by
    rw [out.mem,r.mem]
    rfl
  have g : KeepsRegs [0,1,2,6,7,8] x.regs z.regs := by
    refine KeepsRegs.trans (r.regs.mono ?_) (out.regs.mono ?_) <;>
      intro j hj <;> simp at hj <;> simp <;> grind
  refine ⟨⟨⟨?_,?_,?_,?_,?_⟩,?_,?_,?_⟩,out.pc,out.code,mem⟩
  · exact (g 4 (by decide) (by decide)).trans c.sp
  · exact (g 5 (by decide) (by decide)).trans c.bp
  · exact (g 3 (by decide) (by decide)).trans c.error
  · exact (g 13 (by decide) (by decide)).trans c.r13
  · exact (g 15 (by decide) (by decide)).trans c.r15
  · exact (g 12 (by decide) (by decide)).trans c.row
  · exact (g 14 (by decide) (by decide)).trans c.index
  · have := stack.1
    rw [mem,recorded,marked]
    simp (disch := (unfold Separate; simp [BitVec.toNat_add]; omega)) only [read_past]
    exact c.dil

theorem fold (cold : Inside Workspace.cold s 160) (c : Loaded s src info i x y)
    (l : ProcRecovery.Scan.Fixed s src entry n x.ram) (v : ProcRecovery.Scan.Values s a x.ram)
    (hi : i < n.toNat) (small : n.toNat ≤ 16) :
    GuardCert 31 y (Next s src info entry n i (a.update entry x.ram i) x.ram) := by
  have stack : Inside Workspace s 160 := cold.mono fun _ hp => hp.1
  have fixed := l.frame stack (c.frame.mono fun _ h => .inr (.inl h))
  have vals := v.frame stack (c.frame.mono fun _ h => .inr (.inr h))
  refine (Cold.Scan.mark cold c fixed vals).bind (m := 21) fun _ r => ?_
  refine (Cold.Scan.finishMark cold c.toWaiting vals r).bind (m := 15) fun _ d => ?_
  exact (Cold.Scan.resume stack d fixed hi small).weaken fun _ q =>
    ⟨q.next,q.fixed,q.values,(c.frame.mono fun _ => Or.inl).trans q.frame⟩

theorem loadRow (h : Validate.Caller s ret src info w) (c : Head s src info n i x)
    (l : ProcRecovery.Scan.Fixed s src entry n x.ram) (v : ProcRecovery.Scan.Values s a x.ram)
    (hi : i < n.toNat) (small : n.toNat ≤ 16) (load : phType x.ram (phAt i) = 1)
    (valid : PhdrValid x.ram (phAt i) (elfSrcSize x.ram src)) :
    GuardCert 82 x (Next s src info entry n i (a.update entry x.ram i) x.ram) := by
  have lt : i < 16 := by omega
  refine (Cold.Scan.dispatch c lt (by rw [load]; decide) (by rw [load]; decide)).bind
    (m := 74) fun y r => ?_
  have pc : y.pc = 0x2060b0 := by rw [r.ip,ite_eq_left load]
  rw [← r.mem] at valid l v ⊢
  refine (Cold.Scan.accepted h r.toCursor pc lt valid).bind (m := 41) fun _ ok => ?_
  exact (Cold.Scan.fetch h.low h.high ok lt).bind (m := 31) fun _ d => Cold.Scan.fold (Area.ProcRecovery.Validate.Caller.localArea h) d l v hi small

theorem write {s src info entry ret : Addr} {n : BitVec 16} {a : Acc} {x y w : View}
    (h : Validate.Caller s ret src info w) (c : Complete s src info entry n a x)
    (d : Decision s info x y) : GuardCert 5 y (Written s info entry a.high n x) := by
  have pc : y.pc = 0x206187 := by rw [d.pc,ite_eq_left c.accept]
  have stack : Inside Inputs s 160 := h.localArea.mono fun _ => .inl
  have area := destination h
  have cold := bound area (by have := h.low; have := h.afterSp; omega)
  have first : Inside Workspace.cold info 8 :=
    ⟨by have := area.1; omega,area.2.1,fun _ l u => cold.2.2 _ l (by omega)⟩
  have point : memLoad y.ram (s+72#64) 64 = entry := by rw [d.mem]; exact c.fixed.point
  have brk := d.brk.trans (congrArg aligned c.values.high)
  have count := congrArg (BitVec.setWidth 32) (d.count.trans c.fixed.count)
  have len := count.trans (count32 n)
  apply GuardCert.atPc pc
  journal_wide_step ip206187 with []
  · simp [d.bp,BitVec.add_assoc]; exact stack.sub 72 8 (by decide)
  refine Cold.store ip20618b rfl ?_ (fun _ => ?_) (fun _ => ?_)
  all_goals try direct_wide
  · rw [d.dest]; exact first.mono fun _ hp => hp.1
  · rw [d.dest]; exact first
  refine Cold.store ip20618e rfl ?_ (fun _ => ?_) (fun _ => ?_)
  all_goals try direct_wide
  · rw [d.dest]; exact area.sub 8 8 (by decide)
  · rw [d.dest]; exact cold.sub 8 8 (by decide)
  refine Cold.store ip206192 rfl ?_ (fun _ => ?_) (fun _ => ?_)
  all_goals try direct_regs [Form.store32X,d.bp,BitVec.add_assoc,point,d.dest,brk,len]
  · exact area.sub 16 4 (by decide)
  · exact cold.sub 16 4 (by decide)
  journal_direct_step ip206196 with []
  apply GuardCert.done
  refine ⟨rfl,?_,?_,?_⟩
  · simpa using d.sp
  · simp [Form.xor_self]
  · simp [publish,d.mem]

end Scan

elf_guard Scan.boot
elf_guard Scan.finish
elf_guard Validate.finish
boundary_direction ProcRecovery.Cold.Scan.boot
boundary_direction ProcRecovery.Cold.Scan.finish
boundary_direction ProcRecovery.Cold.Validate.finish

end Kernel.Proofs.Direct.ProcRecovery.Cold
