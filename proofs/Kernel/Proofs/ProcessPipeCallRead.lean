import Kernel.Proofs.SysTransitionReadBodyRxSource

namespace Kernel.Proofs.Direct.ProcessPipeCall
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.PageTable Kernel.Spec.World Kernel.Spec.Statement
open Kernel.Proofs.Direct.SlotModel
open Kernel.Proofs.Direct.SlotModel.SysRead
open Kernel.Proofs.Direct.SlotModel.SysTransition (NonRow PhysKeep phys_kstack)
open Kernel.Proofs.Direct.PrepCopy.Pipe (buf countAddr delta)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 650000

variable {w : InitialWorld} {C : Prop} {x y z u : View} {s ret va : Addr}
  {i p : Fin 16} {m r : Ram} {n : Nat}

def ReadBytes (i p : Fin 16) (x : View) (n : Nat) (r : Ram) : Prop :=
  ∀ d < n, ∃ a, userByteAddress x.ram i (x.regs[2].toNat+d) true a ∧
    peek r a = some (ramReadByte x.ram (PrepCopy.Pipe.ring p (PrepCopy.Pipe.head x.ram p) d))

theorem readFrame (h : ReadBytes i p x n m)
    (fr : Frame (c6iMetalLayout.slotRange i).contains m r) :
    ReadBytes i p x n r := by
  intro d hd
  obtain ⟨a,hit,eq⟩ := h d hd
  exact ⟨a,hit,(fr a (userByteAddress_in_slot hit)).trans eq⟩

private theorem mapped (st : Stack s) (tree : UserState.Tree m i)
    (fr : Frame (stable s) m r) {d : Nat} {a : Addr}
    (hit : userByteAddress r i d true a) : userByteAddress m i d true a := by
  have tables : Frame (c6iMetalLayout.slotTables i).contains m r := by
    refine fr.mono ?_
    intro q hq
    have lo := Nat.le_trans (BootPT.slot_bounds i).1 hq.1
    have := st.hi
    unfold stable Window
    omega
  have eq : walkUserVa r (c6iMetalLayout.slotPml4 i) d =
      walkUserVa m (c6iMetalLayout.slotPml4 i) d := tree.holds.walk_frame tables _ _ _ _
  unfold userByteAddress at hit
  rw [eq] at hit
  exact hit

theorem readCopy (st : Stack s) (ctx : Resident x.ram i)
    (g : Guarded false s ret (delta p) (bump n) 0 x y)
    (b : Buffered false i s ret (countAddr p) (bump n) x u)
    (ring : PrepCopy.Pipe.ReadPost p n y u)
    (c : Copied false i s x.regs[2] (bump n) u z)
    (le : n ≤ 4096) (ok : permitted x i n = 0) :
    ReadBytes i p x n z.ram := by
  obtain ⟨a,v,call,result,test⟩ := c
  have fr := b.src.stored st call
  have pages : Frame (SlotInit.pages i) x.ram a.ram := fr.mono fun _ => st.tables
  have success : v.regs[0] = 0 := result.result.trans
    ((Direct.UserCopy.Access.result_frame pages _ _ _).trans ok)
  have lo := st.lo
  have head : PrepCopy.Pipe.head y.ram p = PrepCopy.Pipe.head x.ram p := by
    have := PrepCopy.Pipe.head_nat p
    refine g.frame.load (a := PrepCopy.Pipe.headAddr p) (n := 32)
      ⟨by omega,by omega,?_⟩
    intro q hq hq'
    unfold Window
    omega
  intro d hd
  obtain ⟨q,hit,copy⟩ := result.bytes success d (by rw [bump,addr_nat (by omega)]; exact hd)
  refine ⟨q,mapped st ctx.tree fr hit,?_⟩
  change peek v.ram q = peek a.ram (buf+bump d) at copy
  have scratch : peek a.ram (buf+bump d) = peek u.ram (buf+bump d) := by
    rw [call.mem]
    apply st.push_frame
    unfold Window
    rw [PrepCopy.Pipe.buf_nat (by omega : d < 4096)]
    omega
  have data := ring.copied d hd
  rw [head] at data
  have same := g.frame (PrepCopy.Pipe.ring p (PrepCopy.Pipe.head x.ram p) d) (by
    simp only [Window,PrepCopy.Pipe.ring_nat,PrepCopy.Pipe.data_nat]
    omega)
  rw [test.mem,copy,scratch,data,same] <;> rfl

def target (m : Ram) (i : Fin 16) (va : Addr) (n : Nat) (a : Addr) (_ : UInt8) : Prop :=
  ∃ d < n, userByteAddress m i (va.toNat+d) true a

abbrev Track (w : InitialWorld) (C : Prop) (m : Ram) (i : Fin 16) (va : Addr) (n : Nat) :=
  HighCert.ATrackC w C PhysKeep (fun _ => False) (target m i va n)

theorem copyTrack (hw : valid w) (Ci : C → i ≠ 0) (st : Stack s) (ctx : Resident m i)
    (va : Addr) (le : n ≤ 4096) :
    ∃ cost, ∀ {x : View}, x.pc = copyPC false → Source m i s va (bump n) x →
      Track w C m i va n cost x (Copied false i s va (bump n) x) := by
  have size : (bump n).toNat ≤ 4096 := by rw [bump,addr_nat (by omega)]; exact le
  obtain ⟨k,run⟩ := StackCopy.UserCopy.Bulk.copyOutEntry hw m i va (bump n)
  refine ⟨1+((k+1)+tests false),?_⟩
  intro x pc src
  refine HighCert.ATrackC.bind (HighCert.ATrackC.ofStack
    (StackCopyX.Local.Kernel.Proofs.Direct.SlotModel.StackCopy.Local.Kernel.Proofs.Direct.SlotModel.SysRead.send
      st pc src.sp) phys_kstack) ?_
  intro a call
  have arg : Direct.UserCopy.Bulk.user (!true) a = buf :=
    (call.regs 2 (by decide) (by decide)).trans src.src
  have rdx : a.regs[2] = buf := by simpa [Direct.UserCopy.Bulk.user] using arg
  have low := src.low st ctx call size
  have log : ∀ q v, Direct.UserCopy.Bulk.journal true a.ram i va buf (bump n).toNat q v →
      target m i va n q v := by
    rintro q v ⟨d,hd,hit,_⟩
    rw [bump,addr_nat (by omega)] at hd
    exact ⟨d,hd,mapped st ctx.tree (src.stored st call) hit⟩
  refine HighCert.ATrackC.bind
    (run (q := buf) (src.request st ctx call) (fun _ _ => by rw [arg]; exact low.buffers _ true)
      (fun _ _ => log) Ci
      (fun _ j hj => SysTransition.low_private (by
        rw [PrepCopy.Pipe.buf_nat (show j < 4096 by omega)]
        omega))
      phys_kstack (fun p hp => by have := hp.bounds; omega)
      (fun j hj => SysTransition.PhysKeep.not_buf (by omega)) (fun _ _ => low.offKey hw)
      (by rw [rdx]; exact Secure.buf_rxOut)) ?_
  intro v c
  refine (HighCert.ATrackC.ofStack
    (StackCopyX.Local.Kernel.Proofs.Direct.SlotModel.StackCopy.Local.Kernel.Proofs.Direct.SlotModel.SysRead.test_copy
      (file := false) c.pc) phys_kstack).weaken ?_
  intro y t
  exact ⟨a,v,call,c,t⟩

open Kernel.Proofs.Direct.PrepCopy.Pipe (headAddr consumeRam)
open Kernel.Proofs.Direct.SlotModel.StackCopyX.Local.Kernel.Proofs.Direct.SlotModel.SysTransition.PhysLocal.Kernel.Proofs.Direct.SlotModel.SysRead
  (buffer_ringTameP consume_ringTameP)

abbrev CommitTrack (w : InitialWorld) (C : Prop) (m : Ram) (i : Fin 16) (va : Addr) (n : Nat) :=
  HighCert.ATrackC w C (NonRow PhysKeep) (fun _ => False) (target m i va n)

theorem consumeTrack (h : Caller s ret x) (st : Stack s)
    (b : Buffered false i s ret (countAddr p) (bump n) x u)
    (c : CopyPost false x.ram i s x.regs[2] (bump n) u z)
    (ok : permitted x i n = 0) (bytes : ReadBytes i p x n z.ram) :
    CommitTrack w C x.ram i x.regs[2] n 16 z
      (fun r => Piped i p s ret n x r ∧ ReadBytes i p x n r.ram) := by
  have pc : z.pc = 0x20264f := c.pc.trans (ite_eq_left ok)
  refine (HighCert.ATrackX.toC (consume_ringTameP (p := p) (n := n) h st pc c.sp
    (b.words_after h st c) (c.r12.trans b.ptrReg) (c.bx.trans b.bx))).weaken ?_
  rintro y ⟨back,mem,fr⟩
  have frame := b.outside st c
  have headAddrEq := PrepCopy.Pipe.head_nat p
  have countAddrEq := PrepCopy.Pipe.count_nat p
  have head : PrepCopy.Pipe.head z.ram p = PrepCopy.Pipe.head x.ram p :=
    frame.load (a := headAddr p) (n := 32) ⟨by omega,by omega,fun _ _ _ => st.low i (by omega)⟩
  have cnt : PrepCopy.Pipe.count z.ram p = PrepCopy.Pipe.count x.ram p :=
    frame.load (a := countAddr p) (n := 32) ⟨by omega,by omega,fun _ _ _ => st.low i (by omega)⟩
  refine ⟨⟨back,(frame.mono fun _ ha => ha.1).trans (fr.mono fun _ ha => ha.2),?_,?_⟩,
    readFrame bytes (fr.mono ?_)⟩
  · rw [PrepCopy.Pipe.head,mem,consumeRam,read_past _ _ _ _ _ (by unfold Separate; omega),
      read_back _ _ _ (by decide) (by decide),PrepCopy.Pipe.newHead,head]
    rfl
  · rw [PrepCopy.Pipe.count,mem,consumeRam,read_back _ _ _ (by decide) (by decide),cnt]
  · intro q hq
    have := Direct.UserCopy.Bulk.slot_high hq
    unfold Window
    omega

theorem readTrack (hw : valid w) (Ci : C → i ≠ 0) (h : Caller s ret x)
    (st : Stack s) (ctx : Resident x.ram i)
    (arg : x.regs[7] = Kernel.Spec.Guarantees.Transport.proc .pinned i) (p : Fin 16)
    (pos : 0 < n) (le : n ≤ 4096) (ok : permitted x i n = 0) :
    ∃ k, ∀ {y}, Guarded false s ret (delta p) (bump n) 0 x y →
      CommitTrack w C x.ram i x.regs[2] n k y
        (fun r => Piped i p s ret n x r ∧ ReadBytes i p x n r.ram) := by
  obtain ⟨cost,run⟩ := copyTrack hw Ci st ctx x.regs[2] le
  refine ⟨(4+(7*n+4))+(cost+16),?_⟩
  intro y g
  refine HighCert.ATrackC.bind
    ((HighCert.ATrackX.toC (buffer_ringTameP (p := p) (n := n) h st arg pos le g)).mono
      (fun _ hp => hp.1)) ?_
  rintro u ⟨b,ring⟩
  refine HighCert.ATrackC.bind ((run b.pc b.src).mono (fun _ hp => hp.1)) ?_
  intro z c
  exact consumeTrack h st b (c.post st b.src) ok (readCopy st ctx g b ring c le ok)

end Kernel.Proofs.Direct.ProcessPipeCall
