import Kernel.Proofs.HighCertRanges
import Kernel.Proofs.HighCertShadow
import Kernel.Proofs.UserCopyRunSlotUAccess
import Kernel.Proofs.UserStateTree

namespace Kernel.Proofs.Direct.HighCert
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.PageTable
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000

variable {w : InitialWorld} {x y z : View} {n : Nat} {q s ret v va len : Addr}
variable {D : Addr → Prop} {J : Addr → UInt8 → Prop} {Q : View → Prop}
variable {u : Fin 16} {m : Ram} {wr : Bool}

theorem Guarded.fixed (proof : Guarded w D J n x Q) (hw : valid w) (safe : Protects w J) :
    Guarded w D J n x (fun y => Q y ∧ Frame (Fixed w) x.ram y.ram) := by
  induction proof with
  | done h => exact .done ⟨h,.refl _⟩
  | step site pub ip g _ ih =>
    refine .step site pub ip g fun sample log => ?_
    exact (ih sample log).weaken fun _ h => ⟨h.1,(log.frame hw safe _).trans h.2⟩

theorem Shadow.restore (out : Shadow w z y) (keep : Frame (Fixed w) x.ram y.ram)
    (fr : Frame D (mask w x).ram z.ram) : Frame D x.ram y.ram := by
  intro p hp
  by_cases key : w.inPayload 3 p
  · exact keep p (.inr (.inl key))
  · exact (out.mem p key).trans ((fr p hp).trans ((Shadow.masked w x).mem p key).symm)

theorem mask_frame (w : InitialWorld) (x : View) :
    Frame (fun p => ¬ w.inPayload 3 p) x.ram (mask w x).ram :=
  fun p hp => ((Shadow.masked w x).mem p hp).symm

theorem mask_slot (hw : valid w) (x : View) (u : Fin 16) :
    Frame (c6iMetalLayout.slotRange u).contains x.ram (mask w x).ram :=
  (mask_frame w x).mono fun _ hit key => (UserRun.fixed_away (i := u) hw (.inr (.inl key))).1 hit

theorem mask_tables (hw : valid w) (x : View) (u : Fin 16) :
    Frame (c6iMetalLayout.slotTables u).contains x.ram (mask w x).ram := by
  apply (mask_frame w x).mono
  intro p hp
  have upper := Nat.lt_of_lt_of_le hp.2 (BootPT.slot_bounds u).2
  rw [payload_iff hw]
  omega

theorem mask_address {a : Nat} (hw : valid w) (tree : UserState.Tree x.ram u) :
    userByteAddress (mask w x).ram u a wr q ↔ userByteAddress x.ram u a wr q := by
  have eq : walkUserVa (mask w x).ram (c6iMetalLayout.slotPml4 u) a =
      walkUserVa x.ram (c6iMetalLayout.slotPml4 u) a :=
    tree.holds.walk_frame (mask_tables hw x u) _ _ _ _
  unfold userByteAddress
  rw [eq]

theorem mask_backed (hw : valid w) (back : UserRun.SlotBacked x.ram u) :
    UserRun.SlotBacked (mask w x).ram u := by
  intro p hp
  rw [mask_slot hw x u p hp]
  exact back p hp

theorem mask_rx {p : Addr} {b : UInt8} (hw : valid w) (tree : UserState.Tree x.ram u)
    (off : OffKey w q n) (log : HighCopy.RxLog (mask w x).ram u va q n p b) :
    HighCopy.RxLog x.ram u va q n p b := by
  obtain ⟨i,hi,map,get⟩ := log
  exact ⟨i,hi,(mask_address hw tree).mp map,((mask_frame w x) _ (off i hi)).symm.trans get⟩

theorem mask_tx {p : Addr} {b : UInt8} (hw : valid w) (tree : UserState.Tree x.ram u)
    (log : HighCopy.TxLog (mask w x).ram u va q n p b) :
    HighCopy.TxLog x.ram u va q n p b := by
  obtain ⟨i,hi,eq,perm,a,map,get⟩ := log
  exact ⟨i,hi,eq,perm,a,(mask_address hw tree).mp map,
    (mask_slot hw x u a (userByteAddress_in_slot map)).symm.trans get⟩

theorem mask_request (hw : valid w) (req : UserCopy.Bulk.Request m wr u va len s ret x) :
    UserCopy.Bulk.Request m wr u va len s ret (mask w x) := by
  have area : Frame UserMap.layoutArea x.ram (mask w x).ram := by
    apply (mask_frame w x).mono
    intro p hp
    unfold UserMap.layoutArea Window at hp
    rw [payload_iff hw]
    omega
  have stack : OffKey w (s+72) (64/8) := by
    apply OffKey.low hw
    have := req.hi
    rw [BitVec.toNat_add_of_lt (by simp only [BitVec.reduceToNat]; omega)]
    simp only [BitVec.reduceToNat]
    omega
  exact ⟨⟨req.pc,req.sp,req.stack,(OffKey.load (n := 64) stack (mask_frame w x)).trans req.fetch,
      req.target⟩,req.procArg,req.start,req.size,req.data.frame area,
    req.frame.trans ((mask_tables hw x u).mono fun _ h => h.bounds),req.lo,req.hi⟩

theorem Shadow.bulk_post (out : Shadow w z y) (keep : Frame (Fixed w) x.ram y.ram)
    (post : UserCopy.Bulk.Post D s ret v (mask w x) z) : UserCopy.Bulk.Post D s ret v x y := by
  refine ⟨out.pc.trans post.pc,?_,?_,?_,?_,?_,?_,?_,?_,out.restore keep post.frame⟩
  all_goals rw [out.regs]
  · exact post.sp
  · exact post.result
  · exact post.bx
  · exact post.bp
  · exact post.r12
  · exact post.r13
  · exact post.r14
  · exact post.r15

end Kernel.Proofs.Direct.HighCert

namespace Kernel.Proofs.Direct.SlotModel.HighCert
set_option maxHeartbeats 350000
set_option maxRecDepth 8192
slot_rule HighCert.Guarded.fixed
slot_rule HighCert.mask_request
end Kernel.Proofs.Direct.SlotModel.HighCert
