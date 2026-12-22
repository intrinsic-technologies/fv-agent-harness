import Kernel.Proofs.UserAccessTranslate
import Kernel.Proofs.UserStateAccess
import Kernel.Proofs.UserInstrPrefix

namespace Kernel.Proofs.Direct.UserAccess
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World
open scoped X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1400000

variable {i : Fin 16} {s z : BusCpu} {m : Ram}

theorem readFrame (ha : AgreeOn (UserInstr.ReadSet i) m s.external.ram) :
    Frame (UserState.Reads i) s.external.ram m := by
  intro p hp
  apply ha
  rcases hp with slot | ⟨area,other⟩ | tables
  · exact .inl slot
  · refine .inr (.inl ⟨area,?_⟩)
    rintro ⟨j,ne,hj⟩
    exact other j ne hj
  · exact .inr (.inr tables)

variable [inst : Bindings]

theorem variantAttempt (h : UserState.Hardware inst i s) (v : UserInstr.Prefix.Variant i s z)
    (k : Nat) : Attempt inst s.external.ram i (afterFetches z k) := by
  obtain ⟨_,_,_,ha,rfl⟩ := v
  exact ⟨h.machine.transfer rfl,h.root,readFrame (s := s) ha⟩

abbrev ByteResult := UserInstr.Result (BitVec 8 × Address_Translation)

inductive Stages (z : BusCpu) (k : Nat) (ip : Addr) : ByteResult → Prop where
  | gpFault {l : Address_Translation}
      (create : (Create_Logical_Address (nullDataSegment z.CS) ip 8).run (afterFetches z k) =
        (.ok l,afterFetches z (k+1)))
      (fail : (Translate_Logical_To_Linear l .Normal_Alignment z.CS true).run
        (afterFetches z (k+1)) = (.error gp,afterFetches z (k+1))) :
      Stages z k ip (.error gp)
  | pageFault {l a : Address_Translation} {reason : Bool}
      (create : (Create_Logical_Address (nullDataSegment z.CS) ip 8).run (afterFetches z k) =
        (.ok l,afterFetches z (k+1)))
      (lin : (Translate_Logical_To_Linear l .Normal_Alignment z.CS true).run
        (afterFetches z (k+1)) = (.ok a,afterFetches z (k+1)))
      (fail : (Translate_Linear_To_Physical.interpreted a .Memory_Execute).run
        (afterFetches z (k+1)) = (.error (pf ip .Memory_Execute reason),afterFetches z (k+1))) :
      Stages z k ip (.error (pf ip .Memory_Execute reason))
  | fetched {l a p : Address_Translation} {b : BitVec 8}
      (create : (Create_Logical_Address (nullDataSegment z.CS) ip 8).run (afterFetches z k) =
        (.ok l,afterFetches z (k+1)))
      (lin : (Translate_Logical_To_Linear l .Normal_Alignment z.CS true).run
        (afterFetches z (k+1)) = (.ok a,afterFetches z (k+1)))
      (phys : (Translate_Linear_To_Physical.interpreted a .Memory_Execute).run
        (afterFetches z (k+1)) = (.ok p,afterFetches z (k+1)))
      (byte : (Physical_Mem_Fetch p).run (afterFetches z (k+1)) =
        (.ok b,afterFetches z (k+1))) :
      Stages z k ip (.ok (b,p))

theorem Stages.fault {ip : Addr} {k : Nat} {err : Fault} (h : Stages z k ip (.error err)) :
    UserInstr.Prefix.Fault err := by
  cases h with
  | gpFault => exact ⟨⟨GP_Exception,0,0⟩,rfl,.inl rfl⟩
  | @pageFault _ _ reason =>
    exact ⟨⟨PF_Exception,ip,code .Memory_Execute reason⟩,rfl,.inr rfl⟩

theorem stages (h : UserState.Hardware inst i s) (cs : UserInstr.CodeOK s s)
    (holes : Holes s.external.ram) (backed : UserRun.SlotBacked s.external.ram i)
    (k : Nat) (ip : Addr) :
    ∃ r, ∀ z, UserInstr.Prefix.Variant i s z → Stages z k ip r := by
  let l := (logicalAddressFromOracle (afterFetches s k).oracle (nullDataSegment s.CS) s.CPL ip).1
  let a := linearize l ip
  have start (z : BusCpu) (v : UserInstr.Prefix.Variant i s z) :
      (Create_Logical_Address (nullDataSegment z.CS) ip 8).run (afterFetches z k) =
        (.ok l,afterFetches z (k+1)) := by
    have next : {afterFetches z k with oracle := oracleSkip (afterFetches z k).oracle 464} =
        afterFetches z (k+1) := by
      simp only [afterFetches,oracleSkip_oracleSkip,Nat.mul_succ]
    rw [← next]
    obtain ⟨_,_,_,_,rfl⟩ := v
    exact createLogicalAddress_run _ _ _ 8 (by decide)
  have lin (z : BusCpu) (v : UserInstr.Prefix.Variant i s z) :
      (Translate_Logical_To_Linear l .Normal_Alignment z.CS true).run (afterFetches z (k+1)) =
        (if endpoints ip 1 then .ok a else .error gp,afterFetches z (k+1)) := by
    have hw := variantAttempt h v (k+1)
    have seg : SegmentOK l.segment l.offset ip :=
      nullSegment s.CS cs.code cs.data (by rw [cs.stack]; rfl) ip
    obtain ⟨_,_,_,_,rfl⟩ := v
    refine (linear hw.machine h.flat l ip seg (by change (0 : Int) < 1; decide) .Normal_Alignment true).trans ?_
    change (if endpoints ip 1 then Except.ok a else
      if s.CS.is_stack == some true then Except.error ss else Except.error gp,_) = _
    rw [cs.stack]
    rfl
  cases ok : endpoints ip 1 with
  | false =>
    refine ⟨.error gp,fun z v => .gpFault (start z v) ?_⟩
    simpa only [ok,Bool.false_eq_true,↓reduceIte] using lin z v
  | true =>
    have good (z : BusCpu) (v : UserInstr.Prefix.Variant i s z) :
        (Translate_Logical_To_Linear l .Normal_Alignment z.CS true).run (afterFetches z (k+1)) =
          (.ok a,afterFetches z (k+1)) := by
      simpa only [ok,↓reduceIte] using lin z v
    have tables : Tables s.external.ram i :=
      ⟨h.focus.tree,h.focus.boot,h.focus.devices,holes,backed⟩
    have hu : User a := by
      refine ⟨?_,rfl⟩
      unfold Is_User_Mode_Access
      rw [show a.translation_cpl = 3 from h.cpl]
      rfl
    have pos : 0 < a.num_bytes := by change (0 : Int) < 1; decide
    have fit : (a.linear_address.toNat : Int) % 4096 + a.num_bytes ≤ 4096 := by
      change (ip.toNat : Int) % 4096 + 1 ≤ 4096
      omega
    rcases tables.single hu .Memory_Execute pos fit with ⟨reason,fail⟩ | ⟨p,page,run⟩
    · exact ⟨.error (pf ip .Memory_Execute reason),fun z v =>
        .pageFault (start z v) (good z v) (fail _ (variantAttempt h v (k+1)))⟩
    obtain ⟨b,hb⟩ := Option.isSome_iff_exists.mp (backed p page.start)
    refine ⟨.ok (b.toBitVec,singleTranslation a (userWB a p)),?_⟩
    intro z v
    have hw := variantAttempt h v (k+1)
    have hp : UserState.Reads i p := .inl page.start
    have byte : PhysicalMemory.read (afterFetches z (k+1)).external p = some b :=
      (bus_byte _ _ hp.off_uart).trans ((hw.frame _ hp).trans hb)
    exact .fetched (start z v) (good z v) (run _ hw)
      (Walk.fetch _ (hw.machine.env.smrr _) (singleTranslation a (userWB a p)) byte)

end Kernel.Proofs.Direct.UserAccess
