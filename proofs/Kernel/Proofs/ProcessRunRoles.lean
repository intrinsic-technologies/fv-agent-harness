import Kernel.Proofs.ProcessRunGetpid
import Kernel.Proofs.Checked.FirstUser

namespace Kernel.Proofs.Direct.ProcessRun
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform
open Kernel.Spec.Guarantees Kernel.Spec.Guarantees.Transport
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

abbrev field (b : PlatformState) (i : Fin 16) (off : Nat) := procField lm b i off

structure BootFields (b : PlatformState) (i : Fin 16) : Prop where
  pid : field b i lm.procPidOff = (i.val + 1).toUInt32
  uid : field b i lm.procUidOff = (i.val + 1).toUInt32
  net : field b i lm.procNetCapOff = (if i.val = 0 then 1 else 0)
  fs : field b i lm.procFsCapOff = (if i.val = 1 then 1 else 0)
  fork : field b i lm.procCanForkOff = (if i.val = 1 then 1 else 0)

structure BootTable (b : PlatformState) : Prop where
  role : ∀ i : Fin 16, i.val < 3 →
    field b i lm.procStateOff = 1 ∧ field b i 696 = 0 ∧ BootFields b i
  free : ∀ i : Fin 16, 3 ≤ i.val → field b i lm.procStateOff = 0

structure Child (b : PlatformState) (i : Fin 16) : Prop where
  pid : field b i lm.procPidOff ≠ 0
  uid : field b i lm.procUidOff = 2
  net : field b i lm.procNetCapOff = 0
  fs : field b i lm.procFsCapOff = 1
  fork : field b i lm.procCanForkOff = 1

structure Roles (s : TraceStates) (k : Nat) : Prop where
  boot : ∀ i : Fin 16, live lm (s k) i → i.val < 3 →
    original lm s k i ∧ field (s k) i 696 = 0
  child : ∀ i : Fin 16, live lm (s k) i → 3 ≤ i.val → Child (s k) i
  serviceImage : notReplaced lm s k 0

structure SameIdentity (b c : PlatformState) (i : Fin 16) : Prop where
  pid : field c i lm.procPidOff = field b i lm.procPidOff
  parent : i.val < 3 → field c i 696 = field b i 696
  uid : field c i lm.procUidOff = field b i lm.procUidOff
  net : field c i lm.procNetCapOff = field b i lm.procNetCapOff
  fs : field c i lm.procFsCapOff = field b i lm.procFsCapOff
  fork : field c i lm.procCanForkOff = field b i lm.procCanForkOff

def RoleStep (b c : PlatformState) : Prop :=
  ∀ i : Fin 16, live lm c i →
    (live lm b i ∧ SameIdentity b c i) ∨
    (3 ≤ i.val ∧ field b i lm.procStateOff = 0 ∧ Child c i)

def NoServiceExec (b : PlatformState) : Prop :=
  b.cpu.CPL = 0 → b.cpu.RIP = lm.execCloexecPc → regRdi b.cpu ≠ entryAddr 0

variable {b c : PlatformState} {s : TraceStates} {k : Nat} {i : Fin 16}

theorem free_not_live (free : field b i lm.procStateOff = 0) : ¬ live lm b i := by
  unfold live
  unfold field at free
  rw [free]
  decide

theorem Roles.start (first : Kernel.Proofs.Checked.FirstUser s k) (table : BootTable (s k))
    (earlier : ∀ j < k, NoServiceExec (s j)) : Roles s k := by
  refine ⟨?_,?_,earlier⟩
  · intro j h small
    obtain ⟨_,parent,pid,uid,net,fs,fork⟩ := table.role j small
    refine ⟨⟨small,k,Nat.le_refl _,first,?_⟩,parent⟩
    intro t lo hi
    have : t = k := by omega
    subst t
    exact ⟨h,pid,uid,net,fs,fork⟩
  · exact fun j h big => (free_not_live (table.free j big) h).elim

theorem boot_now (h : original lm s k i) : BootFields (s k) i := by
  obtain ⟨_,_,le,_,history⟩ := h
  obtain ⟨_,pid,uid,net,fs,fork⟩ := history k le (Nat.le_refl _)
  exact ⟨pid,uid,net,fs,fork⟩

theorem extend_boot (h : original lm s k i) (now : live lm (s (k+1)) i)
    (eq : SameIdentity (s k) (s (k+1)) i) : original lm s (k+1) i := by
  have f := boot_now h
  obtain ⟨small,start,le,first,history⟩ := h
  refine ⟨small,start,by omega,first,?_⟩
  intro t lo hi
  by_cases old : t ≤ k
  · exact history t lo old
  have : t = k + 1 := by omega
  subst t
  exact ⟨now,eq.pid.trans f.pid,eq.uid.trans f.uid,eq.net.trans f.net,
    eq.fs.trans f.fs,eq.fork.trans f.fork⟩

theorem Roles.advance (r : Roles s k) (step : RoleStep (s k) (s (k+1)))
    (noExec : NoServiceExec (s k)) : Roles s (k+1) := by
  refine ⟨?_,?_,?_⟩
  · intro j now small
    rcases step j now with ⟨prev,eq⟩ | ⟨big,_⟩
    · have before := r.boot j prev small
      exact ⟨extend_boot before.1 now eq,(eq.parent small).trans before.2⟩
    · omega
  · intro j now big
    rcases step j now with ⟨prev,eq⟩ | ⟨_,_,child⟩
    · have f := r.child j prev big
      exact ⟨fun h => f.pid (eq.pid.symm.trans h),eq.uid.trans f.uid,eq.net.trans f.net,
        eq.fs.trans f.fs,eq.fork.trans f.fork⟩
    · exact child
  · intro t lt
    by_cases old : t < k
    · exact r.serviceImage t old
    have : t = k := by omega
    subst t
    exact noExec

theorem nonzero_id (j : Fin 16) : (j.val + 1).toUInt32 ≠ 0 := by
  revert j
  decide

theorem Roles.uid (r : Roles s k) (h : live lm (s k) i) : field (s k) i lm.procUidOff ≠ 0 := by
  by_cases small : i.val < 3
  · rw [(boot_now (r.boot i h small).1).uid]
    exact nonzero_id i
  · rw [(r.child i h (by omega)).uid]
    decide

theorem Roles.pid (r : Roles s k) (h : live lm (s k) i) : field (s k) i lm.procPidOff ≠ 0 := by
  by_cases small : i.val < 3
  · rw [(boot_now (r.boot i h small).1).pid]
    exact nonzero_id i
  · exact (r.child i h (by omega)).pid

theorem Roles.own_child (r : Roles s k) (h : live lm (s k) i) {j : Fin 16}
    (target : live lm (s k) j) (parent : field (s k) j 696 = field (s k) i lm.procPidOff) :
    3 ≤ j.val := by
  by_cases small : j.val < 3
  · exact (r.pid h (parent.symm.trans (r.boot j target small).2)).elim
  · omega

theorem Roles.identities (r : Roles s k) :
    ∀ j, live lm (s k) j → (j.val < 3 → original lm s k j) ∧
      (procField lm (s k) j lm.procNetCapOff ≠ 0 → j = 0 ∧ original lm s k 0) := by
  intro j h
  refine ⟨fun small => (r.boot j h small).1,?_⟩
  intro hasNet
  by_cases small : j.val < 3
  · have orig := (r.boot j h small).1
    have value := (boot_now orig).net
    by_cases serviceSlot : j.val = 0
    · have eq : j = 0 := Fin.ext serviceSlot
      subst j
      exact ⟨rfl,orig⟩
    · exact (hasNet (value.trans (ite_eq_right serviceSlot))).elim
  · exact (hasNet (r.child j h (by omega)).net).elim

theorem Roles.active_service (r : Roles s k) (active0 : active (s k) 0)
    (ready : field (s k) 0 lm.procStateOff = 1)
    (cur : ramReadU32 (s k).cpu.external lm.currentSlotAddr = 0) :
    service lm s k ∧ notReplaced lm s k 0 :=
  ⟨⟨(r.boot 0 (.inl ready) (by decide)).1,active0,cur⟩,r.serviceImage⟩

theorem Roles.restricted (r : Roles s k) (h : live lm (s k) i)
    (small : i.val < 3) (other : i.val ≠ 1) :
    field (s k) i lm.procFsCapOff = 0 ∧ field (s k) i lm.procCanForkOff = 0 := by
  have f := boot_now (r.boot i h small).1
  exact ⟨f.fs.trans (ite_eq_right other),f.fork.trans (ite_eq_right other)⟩

theorem Roles.fork_source (r : Roles s k) (h : live lm (s k) i)
    (cap : field (s k) i lm.procCanForkOff ≠ 0) :
    field (s k) i lm.procUidOff = 2 ∧ field (s k) i lm.procFsCapOff = 1 ∧
    field (s k) i lm.procCanForkOff = 1 := by
  by_cases small : i.val < 3
  · have f := boot_now (r.boot i h small).1
    by_cases tools : i.val = 1
    · exact ⟨f.uid.trans (by rw [tools]; rfl),f.fs.trans (ite_eq_left tools),
        f.fork.trans (ite_eq_left tools)⟩
    · exact (cap (r.restricted h small tools).2).elim
  · have f := r.child i h (by omega)
    exact ⟨f.uid,f.fs,f.fork⟩

end Kernel.Proofs.Direct.ProcessRun
