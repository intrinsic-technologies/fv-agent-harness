import Harness.Proofs.ProcessHighDeliverReturn

set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 2400000
set_option backward.isDefEq.lazyWhnfCore true

namespace JobChannel.HTTPS.Agent.ServiceElf.History.Machine.Delivery.Replay
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open ServiceElf.Transport (CertStep CertWalk CertCursor SafeReturn)
open ToolsArgs (slotSP libSpill)
open JobChannel.Controller (word word32 natWord32 widen32 shrink32)

variable {σ : Type} [PhysicalMemory σ] [Bindings]
  [translation : Translate_Linear_To_Physical.Semantics σ]
  [events : Handle_Vectored_Event.Semantics σ] [MemoryModel σ] [DataModel σ]
  {s t u a b : X86.State σ} {m m' m'' : σ} {x y : Word}
  {P Q : Nat → Prop} {n i j k : Nat} {bs xs ys : Bytes} {c : Region}
variable {r : Routine} {state : History.State} {v : History.State × Bytes} {pc : Nat}
open _root_.JobChannel.Harness
variable {proj body tail : Bytes}

variable {raw : Bytes} {fn : Decoder} {pair : Bytes × Bytes} {items : List Item} {fresh : List Bytes}

def GuestTest (s t : X86.State σ) (used needed : Nat) (accepted : Bool) : Prop :=
  ∃ x y z : X86.State σ,
    CertWalk s x ∧ x.RIP = pcAt 0x2f06 ∧
    (dword x 14).toNat = spaceLeft used ∧
    (if accepted then (dword x 0).toNat = needed ∧ needed ≤ spaceLeft used
     else dword x 0 = 0 ∧ spaceLeft used < needed) ∧
    CertWalk x y ∧ y.RIP = pcAt 0x2f10 ∧ CertStep y z ∧
    z.RIP = pcAt (if accepted then 0x2f12 else 0x2f1f) ∧ CertWalk z t

def Eligible (state : History.State) (pair : Bytes × Bytes) (items : List Item) : Prop :=
  (commands items).isEmpty = false ∧ pair.2 ≠ [] ∧ state.provider.length < 0x400000

def Observed (s : X86.State σ) (state : History.State) (pair : Bytes × Bytes)
    (v : History.State × Bytes) (test : Prop) : Prop :=
  ∃ t, Body .receive s t v ∧ CertWalk s t ∧
    (test → GuestTest s t state.provider.length pair.2.length (!v.2.isEmpty))

theorem Observed.weaken {test more : Prop} (h : Observed s state pair v test)
    (imp : more → test) : Observed s state pair v more := by
  obtain ⟨u,body,path,check⟩ := h
  exact ⟨u,body,path,fun ok => check (imp ok)⟩

theorem Observed.skip {test : Prop} (ret : CertReturns .receive s v) (bad : ¬test) :
    Observed s state pair v test := by
  obtain ⟨u,body,path⟩ := ret
  exact ⟨u,body,path,fun ok => False.elim (bad ok)⟩

structure CertFragment (s t : X86.State σ) (state : History.State) (pair : Bytes × Bytes)
    (items : List Item) (fresh : List Bytes) : Prop extends CertGuarded .receive code s t 0x2f06 where
  ledger : Ledger t.external state pair.1 items fresh
  small : state.provider.length < 0x400000
  size : Cell s t.external 8 (word pair.1.length)
  ptr : gpr t 12 = batchPtr
  cap : gpr t 14 = word (spaceLeft state.provider.length)
  len : gpr t 0 = word (bounded state.provider.length pair.2).length
  count : memLoad t.external 0x100466730 32 = word32 (state.provider.length + 1)
  bytes : Resident t.external providerPtr
    (state.provider ++ 44 :: bounded state.provider.length pair.2)

variable [Separate σ] [StackModel σ]

theorem certFragmentResult (h : CertFragment s t state pair items fresh) :
    Observed s state pair (if pair.2 ≠ [] ∧ state.provider.length + 1 + pair.2.length ≤ 4 * replyMax
      then nextState state pair items fresh else close state) (Eligible state pair items) := by
  obtain ⟨a,pa,ga⟩ := step2f06 (CertCursor.start h.toSite)
  obtain ⟨b,pb,gb,fb⟩ := step2f09 pa
  have hb := h.toCertGuarded.move pb (by rw [gb,ga]; rfl) (by rw [gb,ga]; rfl)
  obtain ⟨c,pc,gc,fc⟩ := step2f0c pb (by rw [addr8 hb.toWork]; exact slotRead hb.toWork 8)
  obtain ⟨u,pu,gu,edge⟩ := step2f10 pc
  have size : spaceLeft state.provider.length < 2^32 := by unfold spaceLeft; omega
  have small := boundSize state.provider.length pair.2
  have n : dword a 1 = (word (bounded state.provider.length pair.2).length + 0xffffffffffffffff).setWidth 32 := by
    rw [dword,ga,h.len]; exact low32 _
  have cap : dword a 14 = word32 (spaceLeft state.provider.length) := by
    rw [dword,ga]; change (gpr t 14).setWidth 32 = _; rw [h.cap,shrink32 size]
  rw [fc,fb,n,cap,natWord32 size] at pu
  simp only [Bool.not_eq_true',decide_eq_false_iff_not,addedGuard (n := (bounded state.provider.length pair.2).length) (by omega) size,fitsBounded h.small] at pu
  have hu := h.toCertGuarded.move pu (by rw [gu,gc,gb,ga]; rfl) (by rw [gu,gc,gb,ga]; rfl)
  have room : (dword t 14).toNat = spaceLeft state.provider.length := by
    rw [dword,h.cap,shrink32 size,natWord32 size]
  split
  next yes =>
    rw [ite_eq_right (fun bad => bad yes)] at hu
    have bound : state.provider.length + 1 + pair.2.length ≤ 0x400000 := yes.2
    have eq : bounded state.provider.length pair.2 = pair.2 :=
      ite_eq_left (by unfold spaceLeft; omega)
    have result := h.bytes
    rw [eq] at result
    have tail : Suffix s u (nextState state pair items fresh) := by
      refine finishNextFrom hu (pu.mem.symm ▸ h.ledger) (by rw [gu,gc,gb,ga]; exact h.ptr)
        ?_ ?_ (pu.mem.symm ▸ h.count) (pu.mem.symm ▸ result) bound
      · rw [gu,gc,addr8 hb.toWork,pb.mem]; exact h.size
      rw [gu,gc,gb,ga]; change gpr t 0 = _; rw [h.len,eq]
    obtain ⟨r,body,path⟩ := tail
    refine ⟨r,body,hu.cert.join path,fun _ => ?_⟩
    change GuestTest s r _ _ (!pair.1.isEmpty)
    have accepted : (!pair.1.isEmpty) = true := by simp [h.ledger.nonempty]
    rw [accepted]
    refine ⟨t,c,u,h.cert,h.rip,room,?_,pc.cert,pc.rip,edge,hu.rip,path⟩
    change (dword t 0).toNat = pair.2.length ∧ pair.2.length ≤ spaceLeft state.provider.length
    rw [dword,h.len,eq,shrink32 (by omega),natWord32 (by omega)]
    exact ⟨rfl,by unfold spaceLeft; omega⟩
  next no =>
    rw [ite_eq_left no] at hu
    obtain ⟨r,body,path⟩ := rejectFrom (state := state) hu
    refine ⟨r,body,hu.cert.join path,fun eligible => ?_⟩
    have large : spaceLeft state.provider.length < pair.2.length := by
      have insufficient : ¬ state.provider.length + 1 + pair.2.length ≤ 0x400000 :=
        fun fit => no ⟨eligible.2.1,fit⟩
      have within := h.small
      unfold spaceLeft; omega
    have empty : bounded state.provider.length pair.2 = [] := ite_eq_right (Nat.not_le.mpr large)
    change GuestTest s r _ _ false
    refine ⟨t,c,u,h.cert,h.rip,room,?_,pc.cert,pc.rip,edge,hu.rip,path⟩
    exact ⟨by rw [dword,h.len,empty]; rfl,large⟩

end JobChannel.HTTPS.Agent.ServiceElf.History.Machine.Delivery.Replay
