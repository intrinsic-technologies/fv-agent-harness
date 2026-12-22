import Kernel.Proofs.PrepCopyControl

namespace Kernel.Proofs.Direct.PrepCopy
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.GrubBoot
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 3500000

macro "copy_ram_entry " h:term:max : tactic => `(tactic|
  (prep_step ip206e60 with [($h).saved]
   · exact ($h).low
   · exact ($h).push
   prep_step ip206e61 with []
   prep_step ip206e64 with [($h).arg]
   prep_step ip206e67 with [($h).len]
   prep_jcc ip206e6a to 0x206e80 else 0x206e6c))

abbrev Copy (x : View) (s dst d a : Addr) (n : Nat) :=
  Loop x s dst d a n false 0x206e70 0x206e80

variable {w : InitialWorld} {l : Loader} {s ret dst d a : Addr} {n i : Nat} {x y : View}

theorem Caller.bound (h : Caller w s ret dst d a n x) : n < 2^64 := by
  by_cases he : n = 0
  · omega
  · have := (h.input he).1
    omega

theorem copyEntry (h : Caller w s ret dst d a n x) (pc : x.pc = 0x206e60) :
    PrepCert.Cert w l (5+Bus.setup n) x (Copy x s dst d a n 0) := by
  have form (af : Bool) (u : Addr) : condHolds 4#4 (testSpec af u u) = (u == 0) :=
    Form.test_equal _ _
  have init := Progress.start x.ram s d a x.regs[5] n false h.spill
  by_cases he : n = 0
  · subst n
    change PrepCert.Cert w l 5 _ _
    apply PrepCert.Cert.atPc pc
    copy_ram_entry h
    apply PrepCert.Cert.done
    refine ⟨?_,?_,?_,?_,?_,?_,init⟩
    · simp [form,next,bump]
    · simp
    · simp
    · simp [h.len]
    · simp
    · intro j hj keep
      simp at keep
      obtain ⟨ne,_,_,sp,bp,_⟩ := keep
      simp [Ne.symm ne,Ne.symm sp,Ne.symm bp]
  · have ne := bump_ne h.bound he
    rw [Bus.setup,ite_eq_right he]
    apply PrepCert.Cert.atPc pc
    copy_ram_entry h
    simp only [form,beq_eq_false_iff_ne.mpr ne,Bool.false_eq_true,ite_false]
    prep_step ip206e6c with []
    prep_step ip206e6e with []
    apply PrepCert.Cert.done
    refine ⟨?_,?_,?_,?_,?_,?_,init⟩
    · simp [next,Ne.symm he]
    · simp
    · simp [he,bump]
    · simp [h.len]
    · simp
    · intro j hj keep
      simp at keep
      obtain ⟨na,nc,_,sp,bp,_⟩ := keep
      simp [Ne.symm na,Ne.symm nc,Ne.symm sp,Ne.symm bp]

theorem copyByte {m : Nat} {Q : View → Prop} (h : Caller w s ret dst d a n x)
    (hi : i < n) (inv : Copy x s dst d a n i y)
    (cont : PrepCert.Cert w l m ⟨0x206e78,
      Vector.set y.regs 7 ((memLoad y.ram (a+bump i) 8).setWidth 64),
      y.flags,memStore y.ram (d+bump i) (memLoad y.ram (a+bump i) 8)⟩ Q) :
    PrepCert.Cert w l (m+2) y Q := by
  have pc : y.pc = 0x206e70 := inv.pc.trans (by simp [next,Nat.ne_of_lt hi])
  have arg : y.regs[6] = a := (inv.regs 6 (by decide) (by decide)).trans h.src
  have idx : y.regs[1] = bump i := inv.idx.trans (ite_eq_right (by omega))
  have rd := readPart (h.input (by omega)) inv.mem.present i 1 (by decide) hi
  apply PrepCert.Cert.atPc pc
  prep_step ip206e70 with [arg,idx]
  · exact rd
  rcases h.destByte hi inv.mem.present with ⟨eq,store⟩ | ⟨high,phys⟩
  · prep_step ip206e74 with [inv.ptr,idx,eq]
    · exact store
    · exact h.write hi _
    exact cont
  · change dst+bump i-0xffff800000000000#64 = d+bump i at phys
    prep_step high206e74 with [PrepCert.Form.storeHigh8X,inv.ptr,idx,phys]
    · exact high
    · exact h.write hi _
    exact cont

theorem copyCycle (h : Caller w s ret dst d a n x) (apart : n ≠ 0 → Separate d n a n)
    (hi : i < n) (inv : Copy x s dst d a n i y) :
    PrepCert.Cert w l 5 y (Copy x s dst d a n (i+1)) := by
  have idx : y.regs[1] = bump i := inv.idx.trans (ite_eq_right (by omega))
  have len : y.regs[2] = bump n := inv.len
  obtain ⟨hd,ha,disj⟩ := apart (by omega)
  have ord : Ordered false d a n := by simp only [Ordered,Bool.false_eq_true,ite_false]; omega
  have st := inv.mem.step hd ha ord hi (i := i) rfl
  apply copyByte h hi inv
  prep_step ip206e78 with [idx,bump_next]
  prep_step ip206e7b with [len,bump_next]
  prep_jcc ip206e7e to 0x206e70 else 0x206e80
  apply PrepCert.Cert.done
  refine ⟨?_,?_,?_,?_,?_,?_,st⟩
  · exact forward_branch _ _ hi h.bound
  · simp [inv.ptr]
  · simp [show n ≠ 0 by omega]
  · simp [len]
  · simp [inv.sp]
  · intro j hj keep
    have nc : 1 ≠ j := fun e => keep (by simp [e])
    have di : 7 ≠ j := fun e => keep (by simp [e])
    simp [nc,di]
    exact inv.regs j hj keep

theorem copyExit (h : Caller w s ret dst d a n x) (inv : Copy x s dst d a n n y) :
    PrepCert.Cert w l 2 y (Post s ret dst d a n x) := by
  have pc : y.pc = 0x206e80 := inv.pc.trans (by simp [next])
  apply PrepCert.Cert.atPc pc
  exact restoreStack h inv ip206e80 ip206e81 (by unfold inText; decide)

theorem memcpy (h : Caller w s ret dst d a n x) (pc : x.pc = 0x206e60)
    (apart : n ≠ 0 → Separate d n a n) :
    PrepCert.Cert w l (Bus.cost n) x (Post s ret dst d a n x) :=
  (copyEntry h pc).bind fun _ start =>
    (PrepCert.Cert.iterate (Copy x s dst d a n) (fun hi => copyCycle h apart hi)
      n (Nat.zero_add n) start).bind fun _ done => copyExit h done

end Kernel.Proofs.Direct.PrepCopy
