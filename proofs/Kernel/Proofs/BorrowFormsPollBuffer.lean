import Kernel.Proofs.BorrowFormsPollFault
import Kernel.Proofs.UserCopyRunLow
import Kernel.Proofs.UserStateRegion
import Kernel.Proofs.ProcRecoveryPresent
import Kernel.Proofs.HighCertCopies

namespace Kernel.Proofs.Direct.SlotModel.Borrow.Poll
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.PageTable Kernel.Spec.Guarantees
open Kernel.Proofs.Direct.Schedule (procAddr)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000

variable {i : Fin 16} {x y z : View} {t ret len va : Addr} {m n r : Ram}
variable {D : Addr → Prop} {J : Addr → UInt8 → Prop}

theorem Stack.shift344 (st : Stack t) : (t-344).toNat = t.toNat-344 :=
  st.down 344 (by decide)

theorem Stack.array (st : Stack t) : Inside Workspace (t-344) 256 :=
  st.inside 344 256 (by decide) (by decide)

theorem Stack.tables (st : Stack t) (fr : Frame (offStack t) m n) :
    Frame (c6iMetalLayout.slotTables i).contains m n := by
  refine fr.mono ?_
  intro p hp
  have := UserState.slot_tables hp
  have := st.lo
  have := st.hi
  unfold offStack Window
  omega

theorem Stack.slot (st : Stack t) (fr : Frame (offStack t) m n) :
    Frame (c6iMetalLayout.slotRange i).contains m n := by
  refine fr.mono ?_
  intro p hp
  have := Direct.UserCopy.Bulk.slot_high hp
  have := st.lo
  have := st.hi
  unfold offStack Window
  omega

theorem Stack.low (st : Stack t) (size : len.toNat ≤ 256) (tree : UserState.Tree m i)
    (back : UserRun.SlotBacked m i) (present : Present m) :
    UserCopy.Bulk.Low i (t-344) len (t-424) m := by
  have := st.lo
  have := st.hi
  refine UserCopy.Bulk.Low.ofPresent tree back (st.inside 344 _ (by decide) (by omega)) ?_ ?_ present
  · rw [st.shift344]; omega
  · unfold Separate
    rw [st.shift440,st.shift344]
    omega

theorem Fetch.low (h : Fetch i t ret x y) (st : Stack t) (small : (count x).toNat ≤ 32)
    (tree : UserState.Tree x.ram i) (back : UserRun.SlotBacked x.ram i)
    (present : Present x.ram) (keep : Direct.HighCert.Backing x.ram y.ram) :
    UserCopy.Bulk.Low i (t-344) (bytes x) (t-424) y.ram :=
  st.low (bytes_bound _ small).2 (tree.frame h.req.frame)
    (fun a ha => keep a (back a ha)) (fun a ha => keep a (present a ha))

theorem Stack.source (st : Stack t) (tree : UserState.Tree m i) (fr : Frame (offStack t) m n)
    {k : Nat} (copied : Direct.UserCopy.Bulk.Bytes false n r i va (t-344) k) :
    Direct.UserCopy.Bulk.Bytes false m r i va (t-344) k := by
  intro j hj
  obtain ⟨p,map,byte⟩ := copied j hj
  have original := st.slot (i := i) fr p (userByteAddress_in_slot map)
  refine ⟨p,?_,byte.trans original⟩
  have same : walkUserVa n (c6iMetalLayout.slotPml4 i) (va.toNat+j) =
      walkUserVa m (c6iMetalLayout.slotPml4 i) (va.toNat+j) :=
    tree.holds.walk_frame (st.tables fr) _ _ _ _
  unfold userByteAddress at map ⊢
  rw [same] at map
  exact map

theorem Stack.copied_frame (st : Stack t) (size : len.toNat ≤ 256)
    (fr : Frame (fun a => ¬ Direct.UserCopy.Bulk.scratch (t-424) a ∧
      ¬ Direct.UserCopy.Bulk.dest false i (t-344) len.toNat a) m n) :
    Frame (fun a => ¬ Window (t.toNat-440) 352 a) m n := by
  refine fr.mono ?_
  intro p hp
  have := st.lo
  unfold Window at hp
  constructor
  · intro hs
    have := st.scratch p hs
    omega
  · change ¬ Window (t-344).toNat len.toNat p
    rw [st.shift344]
    unfold Window
    omega

structure ReadRegs (i : Fin 16) (t : Addr) (x y : View) : Prop where
  sp : y.regs[4] = t-344
  bx : y.regs[3] = buffer x
  bp : y.regs[5] = t-8
  r12 : y.regs[12] = timeout x
  r13 : y.regs[13] = count x
  r14 : y.regs[14] = procAddr i
  r15 : y.regs[15] = bytes x

structure Loaded (i : Fin 16) (t ret : Addr) (x y : View) : Prop extends ReadRegs i t x y where
  pc : y.pc = 0x2086de
  words : Direct.UserCopy.Words (t-48) ret x y.ram
  frame : Frame (offStack t) x.ram y.ram
  contents : Direct.UserCopy.Bulk.Bytes false x.ram y.ram i (buffer x) (t-344) (bytes x).toNat

theorem Fetch.loaded (h : Fetch i t ret x y) (st : Stack t) (proc : x.regs[7] = procAddr i)
    (small : (count x).toNat ≤ 32) (tree : UserState.Tree x.ram i)
    (good : Direct.UserCopy.Access.result x.ram false i (buffer x) (bytes x) = 0)
    (p : Direct.UserCopy.Bulk.Result false i (buffer x) (t-344) (bytes x) (t-424) 0x2086cb y z) :
    Cert 4 z (Loaded i t ret x) := by
  have ok := p.result.trans
    ((Direct.UserCopy.Access.result_frame h.req.frame false (buffer x) (bytes x)).trans good)
  have fr := st.copied_frame (len := bytes x) (bytes_bound _ small).2 p.frame
  have data := st.source tree h.frame (p.bytes ok)
  apply (read_status p.pc).weaken
  intro u q
  have sp : u.regs[4] = t-344 := by
    rw [q.keep 4 (by decide) (by decide),p.sp]
    simp [BitVec.sub_eq_add_neg,BitVec.add_assoc]
  refine ⟨⟨sp,(q.keep 3 (by decide) (by decide)).trans (p.bx.trans h.bx),
    (q.keep 5 (by decide) (by decide)).trans (p.bp.trans h.bp),
    (q.keep 12 (by decide) (by decide)).trans (p.r12.trans h.r12),
    (q.keep 13 (by decide) (by decide)).trans (p.r13.trans h.r13),
    (q.keep 14 (by decide) (by decide)).trans (p.r14.trans (h.r14.trans proc)),
    (q.keep 15 (by decide) (by decide)).trans (p.r15.trans h.r15)⟩,
    q.pc.trans (ite_eq_left ok),?_,?_,?_⟩
  · rw [q.ram]
    refine UserCopy.Words.frame h.words st.saves (fr.mono ?_)
    intro a ha
    rw [st.shift48] at ha
    have := st.lo
    unfold Window at ha ⊢
    omega
  · rw [q.ram]
    refine h.frame.trans (fr.mono ?_)
    intro a ha
    unfold offStack Window at ha
    unfold Window
    omega
  · rw [q.ram]
    exact data

end Kernel.Proofs.Direct.SlotModel.Borrow.Poll
