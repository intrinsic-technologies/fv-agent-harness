import Kernel.Proofs.ProcessRunBoot
import Kernel.Proofs.LoaderBoundarySlot
import Kernel.Proofs.SlotModelOrdinary

namespace Kernel.Proofs.Direct.SlotModel.Kill
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform Kernel.Spec.Guarantees
open Kernel.Proofs.Direct.ProcessRun
open Direct.LoaderBoundary (PidBound)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000
set_option pp.structureInstances false

abbrev stateWord (m : Ram) (i : Fin 16) := memLoad m (fieldAddr i 688) 32
abbrev pidWord (m : Ram) (i : Fin 16) := memLoad m (fieldAddr i 692) 32
abbrev parentWord (m : Ram) (i : Fin 16) := memLoad m (fieldAddr i 696) 32
abbrev nextPid (m : Ram) := memLoad m 0x20d1f4 32

abbrev FamilyRows (m : Ram) : Prop :=
  ∀ i, stateWord m i ≠ 0 →
    (stateWord m i = 1 ∨ stateWord m i = 2 ∨ stateWord m i = 3) ∧
    (parentWord m i).toNat < (pidWord m i).toNat ∧ (pidWord m i).toNat < (nextPid m).toNat

def DistinctPids (m : Ram) : Prop :=
  ∀ i j, stateWord m i ≠ 0 → stateWord m j ≠ 0 → pidWord m i = pidWord m j → i = j

structure Family (m : Ram) : Prop where
  rows : FamilyRows m
  unique : DistinctPids m

instance {m : Ram} : CoeFun (Family m) (fun _ => FamilyRows m) := ⟨Family.rows⟩

theorem DistinctPids.retain {m n : Ram} (h : DistinctPids m)
    (kept : ∀ i, stateWord n i ≠ 0 → stateWord m i ≠ 0 ∧ pidWord n i = pidWord m i) :
    DistinctPids n := by
  intro i j hi hj eq
  obtain ⟨li,pi⟩ := kept i hi
  obtain ⟨lj,pj⟩ := kept j hj
  exact h i j li lj (pi.symm.trans (eq.trans pj))

variable {m n : Ram} {b : PlatformState} {p i : Fin 16} {s : TraceStates} {j : Nat}
  {ip : Addr} {x y : View}

theorem Family.boot (slots : BootTable b) (bound : PidBound b.cpu.external) :
    Family b.cpu.external := by
  constructor
  ·
    intro a used
    by_cases small : a.val < 3
    · obtain ⟨st,pp,fields⟩ := slots.role a small
      have run : stateWord b.cpu.external a = 1 :=
        (field_load b a (off := 688) (by decide)).trans (congrArg UInt32.toBitVec st)
      have parent : parentWord b.cpu.external a = 0 :=
        (field_load b a (off := 696) (by decide)).trans (congrArg UInt32.toBitVec pp)
      have idEq : pidWord b.cpu.external a = (a.val + 1).toUInt32.toBitVec :=
        (field_load b a (off := 692) (by decide)).trans (congrArg UInt32.toBitVec fields.pid)
      have ids : ∀ t : Fin 16, t.val < 3 → 0 < (t.val+1).toUInt32.toBitVec.toNat ∧
          (t.val+1).toUInt32.toBitVec.toNat < 4 := by decide
      rw [parent,idEq]
      exact ⟨.inl run,(ids a small).1,Nat.lt_of_lt_of_le (ids a small).2 bound.1⟩
    · exact (used ((field_load b a (off := 688) (by decide)).trans
        (congrArg UInt32.toBitVec (slots.free a (by omega))))).elim
  · have number (a : Fin 16) (used : stateWord b.cpu.external a ≠ 0) :
        (pidWord b.cpu.external a).toNat = a.val + 1 := by
      have small : a.val < 3 := by
        apply Classical.byContradiction
        intro bad
        exact used ((field_load b a (off := 688) (by decide)).trans
          (congrArg UInt32.toBitVec (slots.free a (by omega))))
      have idEq : pidWord b.cpu.external a = (a.val + 1).toUInt32.toBitVec :=
        (field_load b a (off := 692) (by decide)).trans
          (congrArg UInt32.toBitVec (slots.role a small).2.2.pid)
      rw [idEq]
      exact (show ∀ z : Fin 16, (z.val+1).toUInt32.toBitVec.toNat = z.val+1 by decide) a
    intro i j hi hj eq
    have same := (number i hi).symm.trans ((congrArg BitVec.toNat eq).trans (number j hj))
    exact Fin.ext (Nat.succ.inj same)

theorem counter_eq (h : Frame (Window 0x20d1f4 4) m n) : nextPid n = nextPid m :=
  h.load (n := 32) ⟨by decide,by decide,fun _ lo hi => ⟨lo,hi⟩⟩

theorem role_words (h : Frame RoleBytes m n) (a : Fin 16) :
    stateWord n a = stateWord m a ∧ pidWord n a = pidWord m a ∧ parentWord n a = parentWord m a :=
  ⟨h.load (role_inside a (off := 688) (by decide) (by decide)),
   h.load (role_inside a (off := 692) (by decide) (by decide)),
   h.load (role_inside a (off := 696) (by decide) (by decide))⟩

theorem Family.frame (f : Family m) (roles : Frame RoleBytes m n)
    (counter : Frame (Window 0x20d1f4 4) m n) : Family n := by
  constructor
  ·
    intro a
    obtain ⟨st,idEq,pp⟩ := role_words roles a
    rw [st,idEq,pp,counter_eq counter]
    exact f a
  · apply f.unique.retain
    intro v used
    obtain ⟨st,pid,_⟩ := role_words roles v
    exact ⟨fun z => used (st.trans z),pid⟩

structure MatchChild (p i : Fin 16) (m : Ram) : Prop where
  used : stateWord m i ≠ 0
  parent : parentWord m i = pidWord m p
  alive : stateWord m i ≠ 3

structure Victim (p i : Fin 16) (m : Ram) : Prop where
  caller : stateWord m p = 1
  live : stateWord m i = 1 ∨ stateWord m i = 2
  parent : parentWord m i = pidWord m p
  younger : (pidWord m p).toNat < (pidWord m i).toNat
  child : 3 ≤ i.val

theorem Victim.distinct (v : Victim p i m) : p ≠ i := by
  rintro rfl
  exact (Nat.lt_irrefl _) v.younger

theorem Victim.frame (v : Victim p i m) (fr : Frame RoleBytes m n) : Victim p i n := by
  obtain ⟨si,pi,pp⟩ := role_words fr i
  obtain ⟨sp,cp,_⟩ := role_words fr p
  exact ⟨sp.trans v.caller,by rw [si]; exact v.live,pp.trans (v.parent.trans cp.symm),
    by rw [cp,pi]; exact v.younger,v.child⟩

variable [Kernel.Proofs.NetworkConfig]

theorem Family.victim (f : Family m) (o : SysTransition.Origin s j p ip x)
    (roles : Frame RoleBytes (s j).cpu.external m) (hit : MatchChild p i m) :
    Victim p i m := by
  obtain ⟨states,age,_⟩ := f i hit.used
  have alive : stateWord m i = 1 ∨ stateWord m i = 2 :=
    states.imp_right fun h => h.resolve_right hit.alive
  rw [hit.parent] at age
  have read (a : Fin 16) (off : Nat) (lo : 688 ≤ off) (hi : off ≤ 712) :
      memLoad m (fieldAddr a off) 32 = (field (s j) a off).toBitVec :=
    (roles.load (role_inside a lo hi)).trans (field_load _ a (by omega))
  have old : Transport.live lm (s j) i := by
    have t := read i 688 (by decide) (by decide)
    exact alive.imp (fun r => UInt32.toBitVec_inj.mp (t.symm.trans r))
      (fun r => UInt32.toBitVec_inj.mp (t.symm.trans r))
  have parent : field (s j) i 696 = field (s j) p lm.procPidOff :=
    UInt32.toBitVec_inj.mp ((read i 696 (by decide) (by decide)).symm.trans
      (hit.parent.trans (read p 692 (by decide) (by decide))))
  exact ⟨(read p 688 (by decide) (by decide)).trans (congrArg UInt32.toBitVec o.runnable),
    alive,hit.parent,age,o.roles.own_child (.inl o.runnable) old parent⟩

end Kernel.Proofs.Direct.SlotModel.Kill
