import Harness.Proofs.ProcessHighDeliverSitesFrom2bca
import Harness.Proofs.ProcessHighDeliverSitesFrom2e67
import Harness.Proofs.HighAdmitWork
import Harness.Proofs.ServiceHistoryDeliveryFragment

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

def Suffix (s t : X86.State σ) (v : History.State × Bytes) : Prop :=
  ∃ u, Body .receive s u v ∧ CertWalk t u

theorem Suffix.prepend (h : Suffix s t v) (p : CertWalk a t) : Suffix s a v := by
  obtain ⟨u,body,walk⟩ := h
  exact ⟨u,body,p.join walk⟩

theorem Suffix.wrap (h : Suffix s t v) (p : CertWalk s t) : CertReturns .receive s v :=
  h.prepend p

variable [StackModel σ]

theorem finishFrom (h : CertWork .receive code s t 0x2f23) (ptr : gpr t 0 = Routine.receive.pointer v.2)
    (len : gpr t 2 = word v.2.length) (rep : Rep t.external v.1)
    (out : Resident t.external batchPtr v.2) (sz : v.2.length ≤ 0x100000) :
    Suffix s t v := by
  obtain ⟨b,pb,gb⟩ := step2f23 (CertCursor.start h.toSite)
  have sp : gpr b 4 = slotSP s 6 := by
    rw [gb]
    change stackPtr t + 0x38 = _
    rw [h.sp,localSP,BitVec.sub_add_cancel]
  obtain ⟨u,back,mem,trace⟩ := restoreFrameFrom (h.exit pb sp (x := Routine.receive.pointer v.2)
    (y := word v.2.length) (by rw [gb]; exact ptr) (by rw [gb]; exact len))
  exact ⟨u,⟨back,mem.symm ▸ h.delta,mem.symm ▸ rep,mem.symm ▸ out,sz,mem.symm ▸ h.keepZero⟩,
    pb.cert.join trace⟩

theorem rejectBothFrom (h : CertGuarded .receive code s t 0x2f23)
    (ptr : gpr t 0 = 0) (len : gpr t 2 = 0) : Suffix s t (close state) :=
  finishFrom h.toCertWork ptr len (stopped h.stop) (by intro _ hi; cases hi) (Nat.zero_le _)

theorem rejectPtrFrom (h : CertGuarded .receive code s t 0x2f21)
    (ptr : gpr t 0 = 0) : Suffix s t (close state) := by
  obtain ⟨u,p,g⟩ := step2f21 (CertCursor.start h.toSite)
  refine Suffix.prepend ?_ p.cert
  exact rejectBothFrom (h.move p (by rw [g]; rfl) (by rw [g]; rfl)) (by rw [g]; exact ptr)
    (by rw [g,BitVec.xor_self]; rfl)

theorem rejectFrom (h : CertGuarded .receive code s t 0x2f1f) : Suffix s t (close state) := by
  obtain ⟨u,p,g⟩ := step2f1f (CertCursor.start h.toSite)
  refine Suffix.prepend ?_ p.cert
  exact rejectPtrFrom (h.move p (by rw [g]; rfl) (by rw [g]; rfl))
    (by rw [g,BitVec.xor_self]; rfl)

theorem certRejectBoth (h : CertGuarded .receive code s t 0x2f23) (ptr : gpr t 0 = 0)
    (len : gpr t 2 = 0) : CertReturns .receive s (close state) :=
  (rejectBothFrom h ptr len).wrap h.cert

theorem certRejectPtr (h : CertGuarded .receive code s t 0x2f21) (ptr : gpr t 0 = 0) :
    CertReturns .receive s (close state) := (rejectPtrFrom h ptr).wrap h.cert

theorem certReject (h : CertGuarded .receive code s t 0x2f1f) :
    CertReturns .receive s (close state) := (rejectFrom h).wrap h.cert

variable [Separate σ]

theorem publishFrom (h : CertGuarded .receive code s t 0x2f3b)
    (mode : dword t 0 = v.1.mode.word) (ptr : gpr t 12 = batchPtr) (len : gpr t 1 = word v.2.length)
    (nz : v.2 ≠ []) (sz : v.2.length ≤ 0x100000) (out : Resident t.external batchPtr v.2)
    (fields : v.1.mode ≠ .stop → v.1.mode ≠ .done → Fields t.external v.1) :
    Suffix s t v := by
  have ok : Writable statePtr 4 := .inl (by decide)
  obtain ⟨a,w⟩ := step2f3b h.toSite (h.saved.live.write ok)
  obtain ⟨ha,d,store⟩ := h.toCertWork.store w ok
    (by intro j f; right; change 0x100166694 ≤ j ∧ j < 0x100166698 at f
        change 0x100166694 ≤ j ∧ j < 0x100de79a4; omega)
  have free : Free (Span statePtr 4) 0x100166698 0x1008a7744 := by
    intro j lo _ bad; change 0x100166694 ≤ j ∧ j < 0x100166698 at bad; omega
  have rep : Rep a.external v.1 :=
    ⟨(store (by decide) (by decide)).trans mode,fun x y => (fields x y).move d free⟩
  have addr : batchPtr.toNat = 0x1003666b0 := rfl
  have bytes := d.bytes out (by omega) (free.part (by omega) (by omega))
  obtain ⟨b,pb,gb⟩ := step2f41 (CertCursor.start ha.toSite)
  obtain ⟨c,pc,gc⟩ := step2f44 pb
  obtain ⟨u,pu,gu⟩ := step2f46 pc
  have hu := ha.move pu (by rw [gu,gc,gb]; rfl) (by rw [gu,gc,gb]; rfl)
  refine Suffix.prepend ?_ (.cons w.cert pu.cert)
  refine finishFrom hu ?_ ?_ (pu.mem.symm ▸ rep) (pu.mem.symm ▸ bytes) sz
  · rw [Routine.pointer,ite_eq_right nz,gu,gc,gb,w.regs]; exact ptr
  rw [gu,gc,dword,gb,w.regs]
  change ((gpr t 1).setWidth 32).setWidth 64 = _
  rw [len,shrink32 (by omega)]
  exact widen32 (by omega)

theorem certFinishDone (h : CertGuarded .receive code s t 0x2f32)
    (ledger : Ledger t.external state bs items fresh) (ptr : gpr t 12 = batchPtr)
    (size : Cell s t.external 8 (word bs.length)) : CertReturns .receive s (done state bs fresh) := by
  obtain ⟨a,pa,ga⟩ := step2f32 (CertCursor.start h.toSite)
  have ha := h.move pa (by rw [ga]; rfl) (by rw [ga]; rfl)
  obtain ⟨b,pb,gb⟩ := step2f37 pa (by rw [addr8 ha.toWork]; exact slotRead ha.toWork 8)
  have hb := h.move pb (by rw [gb,ga]; rfl) (by rw [gb,ga]; rfl)
  refine Suffix.wrap ?_ hb.cert
  refine publishFrom hb ?_ ?_ ?_ ledger.nonempty ledger.size (pb.mem.symm ▸ ledger.bytes) ?_
  · rw [dword,gb,ga]; rfl
  · rw [gb,ga]; exact ptr
  · rw [gb,addr8 ha.toWork,pa.mem]; exact size
  exact fun _ bad => (bad rfl).elim

theorem finishNextFrom (h : CertGuarded .receive code s t 0x2f12)
    (ledger : Ledger t.external state pair.1 items fresh)
    (ptr : gpr t 12 = batchPtr) (len : gpr t 1 = word pair.1.length)
    (added : gpr t 0 = word pair.2.length)
    (count : memLoad t.external 0x100466730 32 = word32 (state.provider.length + 1))
    (data : Resident t.external providerPtr (state.provider ++ 44 :: pair.2))
    (fit : state.provider.length + 1 + pair.2.length ≤ 0x400000) :
    Suffix s t (nextState state pair items fresh) := by
  have ok : Writable 0x100466730 4 := .inl (by decide)
  obtain ⟨a,w⟩ := step2f12 h.toSite h.saved.live ok
  obtain ⟨ha,d,v⟩ := h.store w ok
    (by intro j l; right; change 0x100466730 ≤ j ∧ j < 0x100466734 at l
        change 0x100166694 ≤ j ∧ j < 0x100de79a4; omega) (by decide)
  have dv : Delta t.external a.external (fun j => 0x100466730 ≤ j ∧ j < 0x100466734) := d
  have same := ledger.move dv (by unfold Free; intros; omega) (by unfold Free; intros; omega)
  have pos : providerPtr.toNat = 0x100466740 := rfl
  have length : (state.provider ++ 44 :: pair.2).length = state.provider.length + 1 + pair.2.length := by
    rw [List.length_append,List.length_cons]; omega
  have hist : HistoryBytes a.external (state.provider ++ 44 :: pair.2) := by
    refine ⟨?_,by rw [length]; exact fit,dv.bytes data (by rw [length]; omega) (by intros; omega)⟩
    rw [v (by decide) (by decide),count,dword,added,shrink32 (by omega),length]
    exact (BitVec.ofNat_add ..).symm
  obtain ⟨b,pb,gb⟩ := step2f18 (CertCursor.start ha.toSite)
  obtain ⟨u,pu,gu⟩ := step2f1d pb
  have hu := ha.move pu (by rw [gu,gb]; rfl) (by rw [gu,gb]; rfl)
  refine Suffix.prepend ?_ (.cons w.cert pu.cert)
  refine publishFrom hu ?_ ?_ ?_ ledger.nonempty ledger.size (pu.mem.symm ▸ same.bytes)
    (fun _ _ => pu.mem.symm ▸ same.fields hist)
  · rw [dword,gu,gb]; rfl
  · rw [gu,gb,w.regs]; exact ptr
  rw [gu,gb,w.regs]; exact len

end JobChannel.HTTPS.Agent.ServiceElf.History.Machine.Delivery.Replay
