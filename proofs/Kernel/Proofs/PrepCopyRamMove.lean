import Kernel.Proofs.PrepCopyRam

namespace Kernel.Proofs.Direct.PrepCopy
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.GrubBoot
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 4500000

variable {w : InitialWorld} {l : Loader} {s ret d a : Addr}
  {n i : Nat} {x y : View} {rev : Bool}

theorem Caller.lowDest (h : Caller w s ret d d a n x) (ne : n ≠ 0) : PrepCert.Store x.ram d n := by
  rcases h.area ne with ⟨_,low⟩ | ⟨path,_⟩
  · exact low
  · have := path.offset
    omega

macro "move_ram_dispatch " h:term:max : tactic => `(tactic|
  (prep_step ip206e90 with [($h).saved]
   · exact ($h).low
   · exact ($h).push
   prep_step ip206e91 with []
   prep_step ip206e94 with [($h).arg]
   prep_step ip206e97 with [($h).arg,($h).src]
   prep_jcc ip206e9a to 0x206ec2 else 0x206e9c))

theorem moveEntry (h : Caller w s ret d d a n x) (pc : x.pc = 0x206e90) :
    PrepCert.Cert w l (7+Bus.setup n) x (Move x s d a n (backwards d a) 0) := by
  have form (af : Bool) (u : Addr) : condHolds 4#4 (testSpec af u u) = (u == 0) :=
    Form.test_equal _ _
  have choose : condHolds 3#4 (cmpSpec d a) = decide (a.toNat ≤ d.toNat) := direction d a
  have init := Progress.start x.ram s d a x.regs[5] n (backwards d a) h.spill
  by_cases he : n = 0
  · subst n
    change PrepCert.Cert w l 7 _ _
    apply PrepCert.Cert.atPc pc
    move_ram_dispatch h
    by_cases dir : a.toNat ≤ d.toNat
    case' pos =>
      simp only [choose,decide_eq_true dir,ite_true]
      prep_step ip206ec2 with [h.len]
      prep_jcc ip206ec5 to 0x206ee2 else 0x206ec7
    case' neg =>
      simp only [choose,decide_eq_false dir,Bool.false_eq_true,ite_false]
      prep_step ip206e9c with [h.len]
      prep_jcc ip206e9f to 0x206ee2 else 0x206ea1
    all_goals
      apply PrepCert.Cert.done
      refine ⟨?_,?_,?_,?_,?_,?_,init⟩
      · simp [form,next,moveStop,bump]
      · simp
      · simp
      · simp [h.len]
      · simp
      · intro j hj keep
        simp at keep
        obtain ⟨na,_,_,sp,bp,_⟩ := keep
        simp [Ne.symm na,Ne.symm sp,Ne.symm bp]
  · have ne := bump_ne h.bound he
    rw [Bus.setup,ite_eq_right he]
    apply PrepCert.Cert.atPc pc
    move_ram_dispatch h
    by_cases dir : a.toNat ≤ d.toNat
    case' pos =>
      simp only [choose,decide_eq_true dir,ite_true]
      prep_step ip206ec2 with [h.len]
      prep_jcc ip206ec5 to 0x206ee2 else 0x206ec7
      simp only [form,beq_eq_false_iff_ne.mpr ne,Bool.false_eq_true,ite_false]
      prep_step ip206ec7 with []
      prep_step ip206eca with []
    case' neg =>
      simp only [choose,decide_eq_false dir,Bool.false_eq_true,ite_false]
      prep_step ip206e9c with [h.len]
      prep_jcc ip206e9f to 0x206ee2 else 0x206ea1
      simp only [form,beq_eq_false_iff_ne.mpr ne,Bool.false_eq_true,ite_false]
      prep_step ip206ea1 with []
      prep_step ip206ea3 with []
    all_goals
      apply PrepCert.Cert.done
      refine ⟨?_,?_,?_,?_,?_,?_,init⟩
      · simp [next,Ne.symm he,moveBody,backwards,dir]
      · simp
      · simp [he,bump,h.len,backwards,dir]
      · simp [h.len]
      · simp
      · intro j hj keep
        simp at keep
        obtain ⟨na,nc,_,sp,bp,_⟩ := keep
        simp [Ne.symm na,Ne.symm nc,Ne.symm sp,Ne.symm bp]

theorem moveForward (h : Caller w s ret d d a n x) (hi : i < n)
    (ord : Ordered false d a n) (inv : Move x s d a n false i y) :
    PrepCert.Cert w l 5 y (Move x s d a n false (i+1)) := by
  have ne : n ≠ 0 := by omega
  have pc : y.pc = 0x206eb0 := inv.pc.trans (by simp [next,Nat.ne_of_lt hi,moveBody])
  have arg : y.regs[6] = a := (inv.regs 6 (by decide) (by decide)).trans h.src
  have idx : y.regs[1] = bump i := inv.idx.trans (ite_eq_right ne)
  have len : y.regs[2] = bump n := inv.len
  have inp := h.input ne
  have area := h.lowDest ne
  have read := readPart inp inv.mem.present i 1 (by decide) hi
  have write := storePart area inv.mem.present i 1 (by decide) hi
  have hd := area.1.1
  have ha := inp.1
  have st := inv.mem.step (by omega) (by omega) ord hi (i := i) rfl
  apply PrepCert.Cert.atPc pc
  prep_step ip206eb0 with [arg,idx]
  · exact read
  prep_step ip206eb4 with [inv.ptr,idx]
  · exact write
  · exact h.write hi _
  prep_step ip206eb8 with [idx,bump_next]
  prep_step ip206ebb with [len,bump_next]
  prep_jcc ip206ebe to 0x206eb0 else 0x206ec0
  apply PrepCert.Cert.done
  refine ⟨?_,?_,?_,?_,?_,?_,st⟩
  · rw [show moveStop false n = 0x206ec0 by simp [moveStop,ne]]
    exact forward_branch _ _ hi (by omega)
  · simp [inv.ptr]
  · simp [ne]
  · simp [len]
  · simp [inv.sp]
  · intro j hj keep
    have nc : 1 ≠ j := fun e => keep (by simp [e])
    have di : 7 ≠ j := fun e => keep (by simp [e])
    simp [nc,di]
    exact inv.regs j hj keep

theorem moveReverse (h : Caller w s ret d d a n x) (hi : i < n)
    (ord : Ordered true d a n) (inv : Move x s d a n true i y) :
    PrepCert.Cert w l 5 y (Move x s d a n true (i+1)) := by
  have ne : n ≠ 0 := by omega
  have pc : y.pc = 0x206ed0 := inv.pc.trans (by simp [next,Nat.ne_of_lt hi,moveBody])
  have arg : y.regs[6] = a := (inv.regs 6 (by decide) (by decide)).trans h.src
  have idx : y.regs[1] = bump (n-i) := inv.idx.trans (ite_eq_right ne)
  have len : y.regs[2] = bump (n-i) := inv.len
  have inp := h.input ne
  have area := h.lowDest ne
  have fit : n-(i+1) < n := by omega
  have read := readPart inp inv.mem.present (n-(i+1)) 1 (by decide) fit
  have write := storePart area inv.mem.present (n-(i+1)) 1 (by decide) fit
  have hd := area.1.1
  have ha := inp.1
  have st := inv.mem.step (by omega) (by omega) ord hi (i := n-(i+1)) rfl
  apply PrepCert.Cert.atPc pc
  prep_step ip206ed0 with [arg,len,reverse_ea a hi]
  · exact read
  prep_step ip206ed5 with [inv.ptr,len,reverse_ea d hi]
  · exact write
  · exact h.write fit _
  prep_step ip206eda with [Form.dec64,idx,decrement _ hi]
  prep_step ip206edd with []
  prep_jcc ip206ee0 to 0x206ed0 else 0x206ee2
  apply PrepCert.Cert.done
  refine ⟨?_,?_,?_,?_,?_,?_,st⟩
  · exact reverse_branch _ _ _ hi (by omega)
  · simp [inv.ptr]
  · simp [ne]
  · simp
  · simp [inv.sp]
  · intro j hj keep
    have nc : 1 ≠ j := fun e => keep (by simp [e])
    have di : 7 ≠ j := fun e => keep (by simp [e])
    have nd : 2 ≠ j := fun e => keep (by simp [e])
    simp [nc,di,nd]
    exact inv.regs j hj keep

theorem moveCycle (h : Caller w s ret d d a n x) (hi : i < n)
    (ord : Ordered rev d a n) (inv : Move x s d a n rev i y) :
    PrepCert.Cert w l 5 y (Move x s d a n rev (i+1)) := by
  cases rev
  · exact moveForward h hi ord inv
  · exact moveReverse h hi ord inv

theorem moveExit (h : Caller w s ret d d a n x) (inv : Move x s d a n rev n y) :
    PrepCert.Cert w l (extra rev n + 2) y (Post s ret d d a n x) := by
  have pc : y.pc = moveStop rev n := inv.pc.trans (by simp [next])
  have ep : PrepCert.Cert w l 2 {y with pc := 0x206ee2} (Post s ret d d a n x) :=
    restoreStack h inv ip206ee2 ip206ee3 (by unfold inText; decide)
  apply PrepCert.Cert.atPc pc
  cases rev
  · by_cases he : n = 0
    · simpa [moveStop,extra,he] using ep
    · simp only [moveStop,extra,Bool.false_eq_true,ite_false,he]
      prep_jmp8 ip206ec0 to 0x206ee2
      exact ep
  · exact ep

theorem memmove (h : Caller w s ret d d a n x) (pc : x.pc = 0x206e90) :
    PrepCert.Cert w l (moveCost d a n) x (Post s ret d d a n x) :=
  (moveEntry h pc).bind fun _ start =>
    (PrepCert.Cert.iterate (Move x s d a n (backwards d a))
      (fun hi => moveCycle h hi (move_order d a n)) n (Nat.zero_add n) start).bind
        fun _ done => moveExit h done

end Kernel.Proofs.Direct.PrepCopy
