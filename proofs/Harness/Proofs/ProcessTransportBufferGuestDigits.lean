import Harness.Proofs.ProcessTransportBufferGuestArithmetic
import Harness.Proofs.ProcessTransportCertStore

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxHeartbeats 2600000
set_option maxRecDepth 16384

namespace JobChannel.HTTPS.Agent.ServiceElf.Buffer.Certified
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open ServiceElf.Ops Http.Cpu ServiceElf.Transport
open Launch.Machine (pushFrameStep textEnd srcEnd)
open ToolsArgs (CStringAt)

attribute [local instance] SiteScope.noFill

variable {σ : Type} [PhysicalMemory σ] [Bindings]
    [trans : Translate_Linear_To_Physical.Semantics σ]
    [event : Handle_Vectored_Event.Semantics σ] [MemoryModel σ]
    {s t u root origin : X86.State σ} {i j n : Nat} {ra v d base used cap src : Word}
    {xs : Bytes} {vs : List Word}

open Decimal (num amount)

variable [DataModel σ]

theorem back (h : At s 0x24a) (bound : n ≤ 4194304)
    (origin : gpr s 8 = num n) (q : gpr s 2 = num (n/10)) :
    ∃ t, ProtectedPath s t (if n < 10 then 0x256 else 0x229) ∧
      gpr t 6 = gpr s 6 - 1 ∧ gpr t 8 = num (n/10) ∧ Keep s t [6,8] := by
  obtain ⟨a,pa,ga⟩ := (ProtectedPath.start h).edit (op := op24a h.wide) 0x24d 6
    (gpr s 6 - 1) (pinned24a h.wide) h.ip rfl rfl
  obtain ⟨b,pb,gb,eb⟩ := pa.plain (op := op24d h.wide) 0x251
    (pinned24d h.wide) pa.ip rfl rfl
  obtain ⟨c,step,r,e,m⟩ := Ops.advance (i := op251 h.wide)
    (pinned251 h.wide) pb.mapped pb.ready pb.ip
  have pc : ProtectedPath s c 0x254 := pb.next
    (.ofStep pb.toAt (op251 h.wide) pb.ip (pinned251 h.wide)
      (by decide) (by rw [e.rip]; change SafeEdge 0x251 (pcAt 0x254); decide) step) r e.rip m
  have gc : gpr c = setReg (gpr b) 8 (gpr b 2) := by
    refine written (s := b) (t := c) (d := 8) e.writes ?_
    intro j ne
    exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 8,.rip]; simp; exact ne) rfl
  have fc : CoreTransfer.status c = CoreTransfer.status b :=
    e.agrees.agree .flags (by change _ ∉ [Component.reg 8,.rip]; decide) rfl
  have fb : CoreTransfer.status b = cmpSpec (gpr a 8) 9 := sameFlags eb.flags
  obtain ⟨t,pt,gt⟩ := pc.branch (op := op254 h.wide) 0x229 0x256 7
    (pinned254 h.wide) pc.ip rfl rfl
  rw [CoreTransfer.cond,condHolds_7,fc,fb,Refine.cmpSpec_CF,cmpSpec_ZF,Refine.toNat_lt_or_beq] at pt
  have val : (gpr a 8).toNat = n := by
    rw [ga]
    change (gpr s 8).toNat = _
    rw [origin,num,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
  rw [val] at pt
  change ProtectedPath s t (if !decide (n ≤ 9) then 0x229 else 0x256) at pt
  refine ⟨t,?_,by rw [gt,gc,gb,ga]; rfl,by rw [gt,gc,gb,ga]; exact q,?_⟩
  · by_cases lt : n < 10
    · rw [ite_eq_left lt]
      rw [decide_eq_true (by omega)] at pt; exact pt
    · rw [ite_eq_right lt]
      rw [decide_eq_false (by omega)] at pt; exact pt
  · intro j hj
    simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at hj
    rw [gt,gc,gb,ga]; simp only [setReg,hj.1,hj.2,ite_false]

structure Digit (s t : X86.State σ) (n i : Nat) : Prop where
  pos : At t (if n < 10 then 0x256 else 0x229)
  walk : CertWalk s t
  safe : srcEnd + 1 ≤ (gpr s 6).toNat → ProtectedWalk s t
  saved : Keep s t Decimal.scratch
  ptr : (gpr t 6).toNat + 1 = (gpr s 6).toNat
  number : gpr t 8 = num (n/10)
  count : gpr t 1 = amount (i+1)
  delta : Binary.Change s t (gpr t 6).toNat (gpr s 6).toNat
  val : PhysicalMemory.read t.external (gpr t 6) = some (Decimal.byte n)

variable [Separate σ]

theorem step (h : At s 0x229) (origin : gpr s 8 = num n) (bound : n ≤ 4194304)
    (factor : gpr s 9 = 0xcccccccccccccccd) (inc : gpr s 10 = 0x100000000)
    (count : gpr s 1 = amount i) (lo : textEnd + 1 ≤ (gpr s 6).toNat)
    (dest : DataWritable s (gpr s 6 - 1) 1) : ∃ t, Digit s t n i := by
  obtain ⟨a,pa,qa,cnt,ka⟩ := divide h factor inc count
  have val := origin
  rw [show (gpr s 8).toNat = n by rw [origin,num,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]] at qa
  obtain ⟨b,pb,vb,kb⟩ := encode pa.toAt ((ka 8 (by decide)).trans val) qa
  have path := pa.join pb
  have addr : gpr b 6 + (-1#64) = gpr s 6 - 1 := by
    rw [kb 6 (by decide),ka 6 (by decide),BitVec.sub_eq_add_neg]; rfl
  have prev : (gpr s 6 - 1).toNat + 1 = (gpr s 6).toNat := by
    rw [BitVec.toNat_sub_of_le (by change 1 ≤ (gpr s 6).toNat; omega)]
    change (gpr s 6).toNat - 1 + 1 = _
    omega
  have wr := dest.of_external_eq path.mem
  obtain ⟨c,pc,st⟩ := packetStore pb.toAt (op := op246 h.wide) 0x24a (gpr s 6 - 1)
    (Decimal.byte n).toBitVec wr (by omega) (pinned246 h.wide)
    ⟨pb.ip,by rw [← addr] at wr; exact wr⟩ rfl (by rw [← addr,← vb]; rfl)
  have orig : gpr c 8 = num n := by rw [st.regs,kb 8 (by decide),ka 8 (by decide),val]
  obtain ⟨t,pt,ptr,q,kt⟩ := back pc bound orig (by rw [st.regs,kb 2 (by decide),qa])
  rw [st.regs,kb 6 (by decide),ka 6 (by decide)] at ptr
  refine ⟨t,pt.toAt,path.walk.join (.cons st.cert pt.walk),?_,?_,by rw [ptr,prev],q,
    by rw [kt 1 (by decide),st.regs,kb 1 (by decide),cnt],?_,?_⟩
  · intro high
    have write := arrive st.cert (ProtectedWrite.stack st.change (by omega)) pc.ip
    exact path.safe.join (write.join pt.safe)
  · intro j hj
    have free : ∀ j, j ∉ Decimal.scratch → j ∉ ([6,8] : List Reg) ∧
        j ∉ ([0,11] : List Reg) ∧ j ∉ ([0,1,2] : List Reg) := by decide
    obtain ⟨t₀,b₀,a₀⟩ := free j hj
    rw [kt j t₀,st.regs,kb j b₀,ka j a₀]
  · rw [ptr]
    exact ((Binary.Change.still path.mem).then
      (st.change.expand (Nat.le_refl _) (Nat.le_of_eq prev))).then (.still pt.mem)
  · have w : PutByte b c 0x24a (gpr s 6 - 1) (Decimal.byte n).toBitVec :=
      ⟨st.next,st.ready,st.rip,st.regs,st.mem,st.access⟩
    rw [pt.mem,ptr,w.read]

structure Digits (s t : X86.State σ) (n i : Nat) : Prop where
  pos : At t 0x256
  walk : CertWalk s t
  safe : srcEnd + (Http.decimal n).length ≤ (gpr s 6).toNat → ProtectedWalk s t
  saved : Keep s t Decimal.scratch
  ptr : (gpr t 6).toNat + (Http.decimal n).length = (gpr s 6).toNat
  count : gpr t 1 = amount (i + (Http.decimal n).length)
  delta : Binary.Change s t (gpr t 6).toNat (gpr s 6).toNat
  data : Resident t.external (gpr t 6) (Http.decimal n)

theorem digits (h : At s 0x229) (origin : gpr s 8 = num n) (bound : n ≤ 4194304)
    (factor : gpr s 9 = 0xcccccccccccccccd) (inc : gpr s 10 = 0x100000000)
    (count : gpr s 1 = amount i) (lo : textEnd + (Http.decimal n).length ≤ (gpr s 6).toNat)
    (dest : ∀ x : Word, (gpr s 6).toNat ≤ x.toNat + (Http.decimal n).length →
      x.toNat < (gpr s 6).toNat → DataWritable s x 1) :
    ∃ t, Digits s t n i := by
  induction n using Nat.strongRecOn generalizing s i with
  | ind n ih =>
    have positive := (Decimal.width n bound).1
    have prev : (gpr s 6 - 1).toNat + 1 = (gpr s 6).toNat := by
      rw [BitVec.toNat_sub_of_le (by change 1 ≤ (gpr s 6).toNat; omega)]
      change (gpr s 6).toNat - 1 + 1 = _
      omega
    obtain ⟨a,d⟩ := step h origin bound factor inc count (by omega)
      (dest _ (by omega) (by omega))
    have pa := d.pos
    by_cases lt : n < 10
    · rw [ite_eq_left lt] at pa
      have dec : Http.decimal n = [Decimal.byte n] := by
        rw [Http.decimal,ite_eq_left lt,Decimal.byte,Nat.mod_eq_of_lt lt]
      refine ⟨a,pa,d.walk,by rw [dec]; exact d.safe,d.saved,by rw [dec]; exact d.ptr,by rw [dec]; exact d.count,
        d.delta,by rw [dec]; exact Decimal.singleton d.val⟩
    · rw [ite_eq_right lt] at pa
      have dec : Http.decimal n = Http.decimal (n/10) ++ [Decimal.byte n] := by
        rw [Http.decimal,ite_eq_right lt]; rfl
      rw [dec,List.length_append,List.length_singleton] at lo dest
      have ptr := d.ptr
      obtain ⟨t,r⟩ := ih (n/10) (by omega) (i := i+1) pa d.number (by omega)
        ((d.saved 9 (by decide)).trans factor) ((d.saved 10 (by decide)).trans inc)
        d.count (by omega) (fun x up down => d.delta.write (dest x (by omega) (by omega)))
      have size := r.ptr
      refine ⟨t,r.pos,d.walk.join r.walk,?_,fun j hj => (r.saved j hj).trans (d.saved j hj),
        by rw [dec,List.length_append,List.length_singleton]; omega,?_,
        (d.delta.expand (by omega) (Nat.le_refl _)).then
          (r.delta.expand (Nat.le_refl _) (by omega)),?_⟩
      · intro high
        rw [dec,List.length_append,List.length_singleton] at high
        exact (d.safe (by omega)).join (r.safe (by omega))
      · rw [r.count,dec,List.length_append,List.length_singleton]
        congr 1; omega
      · rw [dec]
        apply r.data.append
        have end_ : bump (gpr t 6) (Http.decimal (n/10)).length = gpr a 6 := by
          have small := (gpr a 6).isLt
          apply BitVec.eq_of_toNat_eq
          rw [bump,BitVec.toNat_add_of_lt] <;> simp only [BitVec.toNat_ofNat] <;> omega
        rw [end_]
        exact Decimal.singleton ((r.delta.other _ (.inr (Nat.le_refl _))).trans d.val)

end JobChannel.HTTPS.Agent.ServiceElf.Buffer.Certified
