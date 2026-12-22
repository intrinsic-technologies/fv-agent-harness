import Kernel.Proofs.HighCertPublicCopy
import Kernel.Proofs.LoaderBoundaryDirectionReport
import Kernel.Proofs.ColdGuardSlotRules

namespace Kernel.Proofs.Direct.HighCertBoot
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open scoped X86.Runtime.Syntax X86.Machine.Hardware
open NicExec (GuardCert SafeJournal)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

variable {s ret dst d src a pc : Addr} {x y : View} {n i : Nat}

theorem pushLog {v : Addr} (stack : Inside Workspace s 8) (hs : 0x1220000 ≤ s.toNat) :
    SafeJournal (Write.store s v).journal := by
  have bound := stack.1
  apply SafeJournal.store <;> unfold Separate <;> simp only [BitVec.reduceToNat] <;> omega

local macro "hc_plain " site:term : tactic => `(tactic|
  (refine GuardCert.issue $site ?_ ?_ (fun _ => SafeJournal.nil) (fun _ => ?_)
   case refine_1 => first | rfl | (direct_normalize; done)
   all_goals try direct_normalize))

local macro "hc_reg " site:term:max " with " "[" facts:term,* "]" : tactic => `(tactic|
  (refine GuardCert.issue $site ?_ ?_ (fun _ => SafeJournal.nil) (fun _ => ?_)
   case refine_1 => first | rfl | (direct_regs [$facts,*]; done)
   all_goals try direct_regs [$facts,*]))

local macro "hc_branch " site:term:max " to " target:term:max " else " fall:term:max : tactic =>
  `(tactic| (refine GuardCert.jcc $site $target $fall (by decide +kernel) (by decide) (by decide) rfl ?_
             all_goals try direct_normalize))

section
open PrepCopy (Loop Progress next bump_ne readback finish)
open PrepCopy.Bus

theorem copyEntry (pc : x.pc = 0x206e60) (sp : x.regs[4] = s+8)
    (arg : x.regs[7] = dst) (len : x.regs[2] = bump n)
    (area : Inside Workspace s 8) (spill : n ≠ 0 → Separate s 8 a n)
    (bound : n < 2^64) (hs : 0x1220000 ≤ s.toNat) :
    GuardCert (5+setup n) x (Loop x s dst d a n false 0x206e70 0x206e80 0) := by
  have off : x.regs[4] - 8#64 = s := by rw [sp]; exact BitVec.add_sub_cancel s 8
  have safe : Inside Workspace (x.regs[4]-8#64) 8 := off.symm ▸ area
  have savedLow : 0x1220000 ≤ (x.regs[4]-8#64).toNat := by rw [off]; exact hs
  have form (af : Bool) (u : Addr) : condHolds 4#4 (testSpec af u u) = (u == 0) :=
    Form.test_equal _ _
  have init := Progress.start x.ram s d a x.regs[5] n false spill
  by_cases he : n = 0
  · subst n
    change GuardCert 5 _ _
    apply GuardCert.atPc pc
    refine GuardCert.issue ip206e60 rfl safe (fun _ => pushLog safe savedLow) fun _ => ?_
    direct_normalize
    hc_plain ip206e61
    hc_plain ip206e64
    hc_reg ip206e67 with [off,arg,len]
    hc_branch ip206e6a to 0x206e80 else 0x206e6c
    apply GuardCert.done
    refine ⟨?_,?_,?_,?_,?_,?_,init⟩
    · simp [form,next,bump]
    · simp
    · simp
    · simp [len]
    · simp
    · intro j hj keep
      simp at keep
      obtain ⟨ne,_,_,sp,bp,_⟩ := keep
      simp [Ne.symm ne,Ne.symm sp,Ne.symm bp]
  · have ne := bump_ne bound he
    rw [setup,ite_eq_right he]
    apply GuardCert.atPc pc
    refine GuardCert.issue ip206e60 rfl safe (fun _ => pushLog safe savedLow) fun _ => ?_
    direct_normalize
    hc_plain ip206e61
    hc_plain ip206e64
    hc_reg ip206e67 with [off,arg,len]
    hc_branch ip206e6a to 0x206e80 else 0x206e6c
    simp only [form,beq_eq_false_iff_ne.mpr ne,Bool.false_eq_true,ite_false]
    hc_plain ip206e6c
    hc_reg ip206e6e with [Form.nop2]
    apply GuardCert.done
    refine ⟨?_,?_,?_,?_,?_,?_,init⟩
    · simp [next,Ne.symm he]
    · simp
    · simp [he,bump]
    · simp [len]
    · simp
    · intro j hj keep
      simp at keep
      obtain ⟨na,nc,_,sp,bp,_⟩ := keep
      simp [Ne.symm na,Ne.symm nc,Ne.symm sp,Ne.symm bp]

theorem copyExit (stack : Inside Workspace s 16) (target : ret.toNat < 2^30)
    (disjoint : n ≠ 0 → Separate s 16 d n) (fetch : memLoad x.ram (s+8) 64 = ret)
    (l : Loop x s dst d a n false 0x206e70 0x206e80 n y) :
    GuardCert 2 y (fun z => PrepCopy.Post s ret dst d a n x z ∧ z.regs[2] = bump n ∧ z.ram = y.ram) := by
  obtain ⟨old,get⟩ := readback stack disjoint fetch l
  have top : Inside Inputs s 8 :=
    ⟨by have := stack.1; omega,stack.2.1,fun p lo hi => .inl (stack.2.2 p lo (by omega))⟩
  have second : Inside Inputs (s+8) 8 := (stack.sub 8 8 (by decide)).mono fun _ => .inl
  have pc : y.pc = 0x206e80 := l.pc.trans (by simp [next])
  apply GuardCert.atPc pc
  hc_plain ip206e80
  · rw [l.sp]; exact top
  refine GuardCert.retTo ip206e81 ret target rfl ?_ ?_ ?_
  · simpa [View.sp,View.reg,l.sp] using second
  · simpa [View.sp,View.reg,l.sp] using get
  apply GuardCert.done
  refine ⟨?_,?_,rfl⟩
  · simpa [View.put,View.sp,View.reg] using finish (ret := ret) l (by have := stack.1; omega) old
  · simpa [View.put] using l.len

end

open HighCopy

theorem copyTail (sep : Separate d n a n) (bound : n < 2^64)
    (hi : i < n) (loop : Loop x s dst d a n i y) :
    GuardCert 3 ⟨0x206e78, Vector.set y.regs 7 ((memLoad y.ram (a+bump i) 8).setWidth 64),
      y.flags,memStore y.ram (d+bump i) (memLoad y.ram (a+bump i) 8)⟩
      (Loop x s dst d a n (i+1)) := by
  have idx : y.regs[1] = bump i := loop.idx.trans (ite_eq_right (by omega))
  have len : y.regs[2] = bump n := loop.len
  obtain ⟨hd,ha,disj⟩ := sep
  have ord : PrepCopy.Ordered false d a n := by
    simp only [PrepCopy.Ordered,Bool.false_eq_true,ite_false]
    omega
  have st := loop.mem.step hd ha ord hi (i := i) rfl
  hc_reg PrepCopy.Bus.ip206e78 with [idx,bump_next]
  hc_reg PrepCopy.Bus.ip206e7b with [Form.cmp64,len,bump_next]
  hc_branch PrepCopy.Bus.ip206e7e to 0x206e70 else 0x206e80
  apply GuardCert.done
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩
  · exact PrepCopy.forward_branch _ _ hi bound
  · simp [loop.ptr]
  · simp [show n ≠ 0 by omega]
  · simp [len]
  · simp [loop.sp]
  · intro j hj keep
    have nc : 1 ≠ j := fun e => keep (by simp [e])
    have di : 7 ≠ j := fun e => keep (by simp [e])
    simp [nc,di]
    exact loop.regs j hj keep
  · exact st

theorem copyRestore (stack : Inside Workspace s 16) (target : ret.toNat < 2^30)
    (disjoint : n ≠ 0 → Separate s 16 d n) (fetch : memLoad x.ram (s+8) 64 = ret)
    (len : x.regs[2] = bump n) (loop : Loop x s dst d a n n y) :
    GuardCert 2 y (Post s ret dst d a n x) := by
  apply (copyExit stack target disjoint fetch loop).weaken
  rintro z ⟨post,rdx,_⟩
  refine ⟨post.pc,post.sp,post.ptr,?_,post.copied,post.frame,post.present⟩
  intro j hj keep
  by_cases h : j = 2
  · subst j
    exact rdx.trans len.symm
  simp at keep
  obtain ⟨na,nc,sp,di⟩ := keep
  exact post.regs j hj (by simp [h,na,nc,sp,di])

theorem restoreFrame (pop : Site pc (Form.pop 0x5d)) (back : Site (pc+1) Form.ret)
    (ip : y.pc = pc) (sp : y.regs[4] = s) (stack : Inside Workspace s 16)
    (target : ret.toNat < 2^30) (fetch : memLoad x.ram (s+8) 64 = ret)
    (sep : n ≠ 0 → Separate s 16 d n)
    (frame : Frame (fun p => ¬ Window d.toNat n p) (memStore x.ram s x.regs[5]) y.ram) :
    GuardCert 2 y (Returned s ret x y) := by
  have limit := stack.1
  have area : Inside (fun p => ¬ Window d.toNat n p) s 16 := by
    refine ⟨limit,stack.2.1,?_⟩
    intro p lo hi
    by_cases he : n = 0
    · unfold Window; omega
    have := (sep he).2.2
    unfold Window
    omega
  have first : Inside (fun p => ¬ Window d.toNat n p) s 8 :=
    ⟨by omega,area.2.1,fun p lo hi => area.2.2 p lo (by omega)⟩
  have old : memLoad y.ram s 64 = x.regs[5] := by
    rw [frame.load first,word64_at]
  have last : Inside (fun p => ¬ Window d.toNat n p) (s+8) 8 := area.sub 8 8 (by decide)
  have get : memLoad y.ram (s+8) 64 = ret := by
    rw [frame.load last,read_past _ _ _ _ _ ?_,fetch]
    unfold Separate
    rw [show (s+8).toNat = s.toNat + 8 from addr_sum _ 8 (by omega)]
    omega
  have top : Inside Inputs s 8 :=
    ⟨by omega,stack.2.1,fun p lo hi => .inl (stack.2.2 p lo (by omega))⟩
  have next : Inside Inputs (s+8) 8 :=
    (stack.sub 8 8 (by decide)).mono fun _ => .inl
  apply GuardCert.atPc ip
  hc_plain pop
  · rw [sp]; exact top
  refine GuardCert.retTo back ret target rfl ?_ ?_ ?_
  · simpa [View.sp,View.reg,sp] using next
  · simpa [View.sp,View.reg,sp] using get
  apply GuardCert.done
  refine ⟨rfl,?_,?_,?_,rfl,rfl⟩
  · simp [View.put,View.sp,View.reg,sp,BitVec.add_assoc]
  · simp [View.put,sp,old]
  · intro j hj free
    simp at free
    simp [View.put,Ne.symm free.1,Ne.symm free.2]

theorem fillTail (h : FillCaller s ret dst d n x) (hi : i < n)
    (loop : FillLoop x s dst d n i y) :
    GuardCert 3 ⟨0x206f04,y.regs,y.flags,memStore y.ram (d+bump i) (Fill.value x).toBitVec⟩
      (FillLoop x s dst d n (i+1)) := by
  have bound := (h.high (by omega)).hi
  have index : y.regs[1] = bump i := loop.index.trans (ite_eq_right (by omega))
  hc_reg Fill.ip206f04 with [index,loop.len,bump_next]
  hc_reg Fill.ip206f07 with [Form.cmp64,index,loop.len,bump_next]
  hc_branch Fill.ip206f0a to 0x206f00 else 0x206f0c
  apply GuardCert.done
  obtain ⟨f,eq⟩ := loop.flags
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,by omega,?_,?_,?_⟩
  · exact Fill.reversed hi (by omega)
  · simp [loop.ptr]
  · simp [show n ≠ 0 by omega]
  · simp [loop.len]
  · simp [loop.sp]
  · intro j hj keep
    have ne : 1 ≠ j := fun e => keep (by simp [e])
    simp [ne]
    exact loop.regs j hj keep
  · rw [eq,Form.overwrite]
    exact ⟨_,rfl⟩
  · intro _
    rw [eq,Form.overwrite]
  · exact Fill.extend (a := d) (f := fun _ => Fill.value x) (i := i) (by omega) loop.filled
  · have addr : (d+bump i).toNat = d.toNat + i := addr_sum _ _ (by omega)
    exact Frame.afterWrite _ (d+bump i) (Fill.value x).toBitVec loop.frame (by omega)
      fun _ out lo up => out (by unfold Window; omega)
  · exact fun p hp => memStore_isSome _ _ _ p (loop.keep p hp)

theorem fillRestore (h : FillCaller s ret dst d n x) (loop : FillLoop x s dst d n n y) :
    GuardCert 2 y (FillPost s ret dst d n x) := by
  have pc : y.pc = 0x206f0c := loop.pc.trans (by simp [Fill.next])
  have sep : n ≠ 0 → Separate s 16 d n := by
    intro ne
    have := h.stack.1
    have := (h.high ne).lo
    have := (h.high ne).hi
    unfold Separate
    omega
  refine (restoreFrame Fill.ip206f0c Fill.ip206f0d pc loop.sp h.stack
    h.target h.fetch sep loop.frame).weaken fun z r => ?_
  refine ⟨r.pc,r.sp,(r.regs 0 (by decide) (by decide)).trans loop.ptr,
    (r.regs 1 (by decide) (by decide)).trans loop.index,r.kept loop.regs (by decide),
    fun ne => r.flags.trans (loop.exit (by omega)),?_,?_,?_,?_⟩
  · rw [r.flags]; exact loop.empty
  · rw [r.ram]; exact loop.filled
  · rw [r.ram]; exact framed h.stack loop.frame
  · rw [r.ram]; exact loop.keep

theorem fillEntry (h : FillCaller s ret dst d n x) (hs : 0x1220000 ≤ s.toNat) :
    GuardCert (5+Fill.setup n) x (FillLoop x s dst d n 0) := by
  have off : x.regs[4] - 8#64 = s := by rw [h.sp]; exact BitVec.add_sub_cancel s 8
  have savedLow : 0x1220000 ≤ (x.regs[4]-8#64).toNat := by rw [off]; exact hs
  have form (af : Bool) (u : Addr) : condHolds 4#4 (testSpec af u u) = (u == 0) :=
    Form.test_equal _ _
  by_cases he : n = 0
  · subst n
    change GuardCert 5 _ _
    apply GuardCert.atPc h.pc
    refine GuardCert.issue Fill.ip206ef0 rfl (saved h.sp h.stack)
      (fun _ => pushLog (saved h.sp h.stack) savedLow) fun _ => ?_
    direct_normalize
    hc_plain Fill.ip206ef1
    hc_plain Fill.ip206ef4
    hc_reg Fill.ip206ef7 with [off,h.arg,h.len]
    hc_branch Fill.ip206efa to 0x206f0c else 0x206efc
    apply GuardCert.done
    refine ⟨?_,?_,?_,?_,?_,?_,⟨_,rfl⟩,by omega,fun _ => ⟨_,rfl⟩,fun _ hi => by omega,
      Frame.refl _,memStore_isSome _ _ _⟩
    · simp [form,Fill.next,bump]
    · simp
    · simp
    · simp [h.len]
    · simp
    · intro j hj keep
      simp at keep
      obtain ⟨bp,ne,_,sp⟩ := keep
      simp [Ne.symm ne,Ne.symm sp,Ne.symm bp]
  · have bound := (h.high he).hi
    have ne : bump n ≠ 0 := by
      intro eq
      have t := congrArg BitVec.toNat eq
      rw [bump,addr_nat (by omega)] at t
      change n = 0 at t
      omega
    rw [Fill.setup,ite_eq_right he]
    apply GuardCert.atPc h.pc
    refine GuardCert.issue Fill.ip206ef0 rfl (saved h.sp h.stack)
      (fun _ => pushLog (saved h.sp h.stack) savedLow) fun _ => ?_
    direct_normalize
    hc_plain Fill.ip206ef1
    hc_plain Fill.ip206ef4
    hc_reg Fill.ip206ef7 with [off,h.arg,h.len]
    hc_branch Fill.ip206efa to 0x206f0c else 0x206efc
    simp only [form,beq_eq_false_iff_ne.mpr ne,Bool.false_eq_true,ite_false]
    hc_plain Fill.ip206efc
    hc_reg Fill.ip206efe with [Form.nop2]
    apply GuardCert.done
    refine ⟨?_,?_,?_,?_,?_,?_,⟨_,rfl⟩,by omega,fun e => False.elim (he e),
      fun _ hi => by omega,Frame.refl _,memStore_isSome _ _ _⟩
    · simp [Fill.next,Ne.symm he]
    · simp
    · simp [he,bump]
    · simp [h.len]
    · simp
    · intro j hj keep
      simp at keep
      obtain ⟨bp,na,nc,sp⟩ := keep
      simp [Ne.symm na,Ne.symm nc,Ne.symm sp,Ne.symm bp]

theorem zeroEntry {p : Addr} (pc : x.pc = 0x206f40) (arg : x.regs[7] = p)
    (h : BusMemory.High dst p 4096) (stack : Inside Workspace (x.regs[4]-8) 8)
    (hs : 0x1220000 ≤ (x.regs[4]-8).toNat) :
    GuardCert 10 x (ZeroPage.Entered x dst) := by
  have choose : (p >>> 32 == 0) = false := beq_eq_false_iff_ne.mpr (high_bits h.lo)
  have addr : 0xffff800000000000#64 + p = dst := kvaddr h
  apply GuardCert.atPc pc
  refine GuardCert.issue ZeroPage.ip206f40 rfl stack (fun _ => pushLog stack hs) fun _ => ?_
  direct_normalize
  hc_plain ZeroPage.ip206f41
  hc_plain ZeroPage.ip206f44
  hc_reg ZeroPage.ip206f47 with [arg,choose,addr]
  hc_reg ZeroPage.ip206f4b with [arg,choose,addr]
  hc_reg ZeroPage.ip206f55 with [arg,choose,addr]
  hc_reg ZeroPage.ip206f58 with [arg,choose,addr]
  hc_reg ZeroPage.ip206f5b with [arg,choose,addr]
  hc_plain ZeroPage.ip206f5f
  hc_plain ZeroPage.ip206f61
  apply GuardCert.done
  refine ⟨rfl,?_,?_,?_,?_,?_,?_,rfl⟩
  · have form (af : Bool) : condHolds 4#4 (testSpec af (p >>> 32) (p >>> 32)) = false :=
      (Form.test_equal _ _).trans choose
    simp [form]
  · simp [Form.xor_self]
  · simp
  · simp
  · intro j hj free
    simp at free
    obtain ⟨a,b,c,d⟩ := free
    simp [Ne.symm a,Ne.symm b,Ne.symm c,Ne.symm d]
  · exact ⟨_,rfl⟩

theorem zeroStart (h : ZeroCaller s ret dst d x) (hs : 0x1220000 ≤ s.toNat) :
    GuardCert 10 x (ZeroLoop x s dst d 0) := by
  have eq : x.regs[4]-8 = s := by rw [h.sp,BitVec.add_sub_cancel]
  have savedLow : 0x1220000 ≤ (x.regs[4]-8).toNat := by rw [eq]; exact hs
  refine (zeroEntry h.pc h.arg h.high (saved h.sp h.stack) savedLow).weaken fun y e => ?_
  have ram : y.ram = memStore x.ram s x.regs[5] := by rw [e.ram,eq]
  refine ⟨e.pc,e.ptr,e.index,e.stack.trans eq,?_,e.flags,fun f => by contradiction,
    fun _ hi => by omega,?_,?_⟩
  · exact e.regs.mono (by simp)
  · rw [ram]; exact Frame.refl _
  · rw [ram]; exact memStore_isSome _ _ _

theorem zeroTail (h : ZeroCaller s ret dst d x) (hi : i < 512)
    (loop : ZeroLoop x s dst d i y) :
    GuardCert 3 ⟨0x206f78,y.regs,y.flags,memStore y.ram (ZeroPage.offset d i) 0#64⟩
      (ZeroLoop x s dst d (i+1)) := by
  hc_reg ZeroPage.ip206f78 with [loop.index,bump_next]
  hc_reg ZeroPage.ip206f7b with [loop.index,bump_next]
  hc_branch ZeroPage.ip206f82 to 0x206f70 else 0x206f84
  apply GuardCert.done
  obtain ⟨f,fl⟩ := loop.flags
  have bound := h.high.hi
  have addr : (ZeroPage.offset d i).toNat = d.toNat + 8*i := addr_sum _ _ (by omega)
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · exact bump_branch (limit := 512) (i+1) hi (by decide) 0x206f70 0x206f84
  · simp [loop.ptr]
  · simp
  · simp [loop.sp]
  · intro j hj ne
    have hj' : 1 ≠ j := fun eq => ne (by simp [eq])
    simp [hj']
    exact loop.regs j hj ne
  · rw [fl,Form.overwrite]
    exact ⟨_,rfl⟩
  · intro e
    rw [fl,Form.overwrite,e]
    rfl
  · intro j hj
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hj) with rfl|lt
    · exact WordAt.write _ _ _
    · have old : (ZeroPage.offset d j).toNat = d.toNat + 8*j := addr_sum _ _ (by omega)
      exact (loop.filled j lt).past (ZeroPage.offset d i) 0 (by unfold Separate; omega)
  · exact Frame.afterWrite _ (ZeroPage.offset d i) 0#64 loop.frame (by omega)
      fun _ out lo up => out (by unfold Window; omega)
  · exact fun p hp => memStore_isSome _ _ _ p (loop.keep p hp)

theorem zeroRestore (h : ZeroCaller s ret dst d x) (loop : ZeroLoop x s dst d 512 y) :
    GuardCert 2 y (ZeroPost s ret dst d x) := by
  have sep : Separate s 16 d 4096 := by
    have := h.stack.1
    have := h.high.lo
    have := h.high.hi
    unfold Separate
    omega
  refine (restoreFrame ZeroPage.ip206f84 ZeroPage.ip206f85 loop.pc loop.sp h.stack
    h.target h.fetch (fun _ => sep) loop.frame).weaken fun z r => ?_
  refine ⟨r.pc,r.sp,(r.regs 0 (by decide) (by decide)).trans loop.ptr,
    (r.regs 1 (by decide) (by decide)).trans loop.index,r.kept loop.regs (by decide),
    r.flags.trans (loop.exit rfl),?_,?_,?_⟩
  · rw [r.ram]; exact cleared_bytes loop.filled
  · rw [r.ram]; exact framed h.stack loop.frame
  · rw [r.ram]; exact loop.keep

theorem smallCall {u : Fin 16} (ip : x.pc = 0x205480) (sp : x.regs[4] = s+16)
    (stack : Inside Workspace s 16) (back : UserRun.SlotBacked x.ram u)
    {t : Nat} (ht : t < 32) (l : Fin 512) (arg : x.regs[7] = SlotMap.base4K u t l)
    (hs : 0x1220000 ≤ s.toNat) :
    let p := SlotMap.base4K u t l
    GuardCert 1 x (ZeroCalled s 0x205485 (kva p) p x) := by
  obtain ⟨_,⟨_,lo,hi⟩,_⟩ := SlotMap.base4K_geometry u ht l
  have present := (small_region (P := HighCert.Writable) back ht l).present
  have off : x.sp - 8 = s+8 := by
    change x.regs[4] - 8 = _
    rw [sp,show s+16 = s+8+8 by rw [BitVec.add_assoc]; rfl,BitVec.add_sub_cancel]
  refine GuardCert.call HighCopy.ip205480 0x206f40 0x205485 (by decide +kernel)
    rfl (by decide) ip ?_ ?_ ?_
  · rw [off]; exact stack.sub 8 8 (by decide)
  · have := stack.1
    rw [off,show (s+8).toNat = s.toNat+8 from addr_sum _ 8 (by omega)]
    omega
  rw [off]
  apply GuardCert.done
  refine ⟨⟨rfl,?_,?_,slot u lo hi,?_,stack,by decide,word64_at _ _ _⟩,?_,rfl,rfl⟩
  · simp [View.put]
  · simp [View.put,arg]
  · exact fun i hit => memStore_isSome _ _ _ _ (present i hit)
  · intro j hj keep
    simp at keep
    simp [View.put,Ne.symm keep]

end Kernel.Proofs.Direct.HighCertBoot

namespace Kernel.Proofs.Direct.LoaderBoundary.Direction
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

boundary_direction HighCertBoot.copyEntry
boundary_direction HighCertBoot.copyTail
boundary_direction HighCertBoot.copyRestore
boundary_direction HighCertBoot.fillEntry
boundary_direction HighCertBoot.fillTail
boundary_direction HighCertBoot.fillRestore
boundary_direction HighCertBoot.zeroStart
boundary_direction HighCertBoot.zeroTail
boundary_direction HighCertBoot.zeroRestore
boundary_direction HighCertBoot.smallCall
end Kernel.Proofs.Direct.LoaderBoundary.Direction
