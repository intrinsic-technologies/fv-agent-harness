import Harness.Proofs.ServiceHttpStack
import Harness.Proofs.ServiceElfOpsUlib
import Harness.Proofs.Broker.CopyState

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxHeartbeats 2000000
set_option maxRecDepth 8192

namespace JobChannel.HTTPS.Agent.ServiceElf.Buffer
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open ServiceElf.Ops Http.Cpu
open Launch.Machine (pushFrameStep textEnd)

variable {σ : Type} [PhysicalMemory σ] [Bindings]
    [trans : Translate_Linear_To_Physical.Semantics σ]
    [event : Handle_Vectored_Event.Semantics σ] [MemoryModel σ]
    [DataModel σ] [StackModel σ] [Separate σ]
    {s t u root : X86.State σ} {i j n : Nat} {ra v d base used cap src : Word} {xs : Bytes} {vs : List Word}

structure Space (s : X86.State σ) (d base used cap : Word) (xs : Bytes) : Prop where
  ptr : gpr s 7 = d
  loadBase : DataReadable s d 8
  loadUsed : DataReadable s (d+8) 8
  loadCap : DataReadable s (d+16) 8
  writable : DataWritable s (d+8) 8
  data : memLoad s.external d 64 = base
  len : memLoad s.external (d+8) 64 = used
  size : memLoad s.external (d+16) 64 = cap
  fits : used.toNat + xs.length < cap.toNat
  positive : 0 < xs.length
  lower : (stackPtr s).toNat + 8 ≤ base.toNat
  upper : base.toNat + cap.toNat ≤ d.toNat
  room : WritableRange s (used+base) xs.length

structure Input (s : X86.State σ) (base used : Word) (xs : Bytes) : Prop where
  source : Binary.ByteSource s (gpr s 6) xs
  ahead : (gpr s 6).toNat + xs.length ≤ (used+base).toNat
  apart : (gpr s 6).toNat + xs.length + 8 ≤ (stackPtr s).toNat ∨
    (stackPtr s).toNat ≤ (gpr s 6).toNat

structure Args (s : X86.State σ) (d base used cap : Word) (xs : Bytes) : Prop
    extends Space s d base used cap xs, Input s base used xs where
  count : (gpr s 2).toNat = xs.length

structure Appended (s t : X86.State σ) (ra d base used : Word) (xs : Bytes)
    (spill : Nat := 8) : Prop where
  walk : Walk s t
  ready : ReadyToStep t
  rip : t.RIP = ra
  rsp : stackPtr t = stackPtr s + 8
  saved : Kept s t
  patch : ∃ a b, Binary.Change s a ((stackPtr s).toNat-spill) (stackPtr s).toNat ∧
    Binary.Change a b (used+base).toNat ((used+base).toNat+xs.length) ∧
    Binary.Change b t (d+8).toNat ((d+8).toNat+8)
  bytes : Resident t.external (used+base) xs
  len : memLoad t.external (d+8) 64 = used + BitVec.ofNat 64 xs.length

omit [StackModel σ] [Separate σ] in
theorem available (h : At s 0x190) (a : Space s d base used cap xs) :
    ∃ t, Http.Cpu.Path s t 0x1ae ∧ gpr t 0 = used ∧
      (gpr t 1).toNat = cap.toNat - used.toNat - 1 ∧ Keep s t [0,1,8,9,10] := by
  obtain ⟨b,pb,gb⟩ := h.start.edit (op := op190 h.wide) 0x194 0
    (memLoad s.external (gpr s 7 + 8) 64) (pinned190 h.wide)
    ⟨h.ip,by change DataReadable s (gpr s 7 + 8) 8; rw [a.ptr]; exact a.loadUsed⟩ rfl rfl
  have src : gpr b 7 = d := by rw [gb]; exact a.ptr
  obtain ⟨c,pc,gc⟩ := pb.edit (op := op194 h.wide) 0x198 8
    (memLoad b.external (gpr b 7 + 16) 64) (pinned194 h.wide)
    ⟨pb.ip,by change DataReadable b (gpr b 7 + 16) 8
              rw [src]; exact a.loadCap.of_external_eq pb.mem⟩ rfl rfl
  rw [a.ptr,a.len] at gb
  rw [pb.mem,src,a.size] at gc
  obtain ⟨e,pe,ge⟩ := pc.edit (op := op198 h.wide) 0x19c 9
    (gpr c 0 + 1) (pinned198 h.wide) pc.ip rfl rfl
  obtain ⟨f,pf,gf⟩ := pe.edit (op := op19c h.wide) 0x19f 10
    (gpr e 0) (pinned19c h.wide) pe.ip rfl rfl
  obtain ⟨g,pg,gg⟩ := pf.edit (op := op19f h.wide) 0x1a2 10
    (~~~gpr f 10) (pinned19f h.wide) pf.ip rfl rfl
  obtain ⟨k,pk,gk⟩ := pg.edit (op := op1a2 h.wide) 0x1a5 10
    (gpr g 10 + gpr g 8) (pinned1a2 h.wide) pg.ip rfl rfl
  obtain ⟨l,pl,gl⟩ := pk.edit (op := op1a5 h.wide) 0x1a7 1
    ((dword k 1 ^^^ dword k 1).setWidth 64) (pinned1a5 h.wide) pk.ip rfl rfl
  obtain ⟨m,pm,gm,em⟩ := pl.plain (op := op1a7 h.wide) 0x1aa
    (pinned1a7 h.wide) pl.ip rfl rfl
  have st : CoreTransfer.status m = cmpSpec (gpr l 8) (gpr l 9) := sameFlags em.flags
  have lt := a.fits
  have nz := a.positive
  have room := cap.isLt
  have cc : cond m 7 = true := by
    rw [CoreTransfer.cond,condHolds_7,st,Refine.cmpSpec_CF,cmpSpec_ZF,Refine.toNat_lt_or_beq]
    rw [gl,gk,gg,gf,ge,gc,gb]
    change (!decide (cap.toNat ≤ (used+1).toNat)) = true
    rw [BitVec.toNat_add_of_lt] <;> simp only [show (1 : Word).toNat = 1 by rfl]
    · rw [decide_eq_false (by omega)]; rfl
    · omega
  obtain ⟨t,pt,gt⟩ := pm.edit (op := op1aa h.wide) 0x1ae 1
    (if cond m 7 then gpr m 10 else gpr m 1) (pinned1aa h.wide) pm.ip rfl rfl
  rw [ite_eq_left cc] at gt
  refine ⟨t,pt,by rw [gt,gm,gl,gk,gg,gf,ge,gc,gb]; rfl,?_,?_⟩
  · rw [gt,gm,gl,gk,gg,gf,ge,gc,gb]
    change (~~~used + cap).toNat = _
    rw [BitVec.toNat_add,BitVec.toNat_not]
    omega
  · intro j hj
    simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at hj
    rw [gt,gm,gl,gk,gg,gf,ge,gc,gb]
    simp only [setReg,hj.1,hj.2.1,hj.2.2.1,hj.2.2.2.1,hj.2.2.2.2,ite_false]

omit [StackModel σ] [Separate σ] in
theorem guard (h : At s 0x190) (a : Args s d base used cap xs) :
    ∃ t, Http.Cpu.Path s t 0x1c2 ∧ gpr t 0 = used ∧ Keep s t [0,1,8,9,10] := by
  obtain ⟨b,pb,val,room,keep⟩ := available h a.toSpace
  obtain ⟨c,pc,gc,ec⟩ := pb.plain (op := op1ae h.wide) 0x1b1
    (pinned1ae h.wide) pb.ip rfl rfl
  have st : CoreTransfer.status c = cmpSpec (gpr b 1) (gpr b 2) := sameFlags ec.flags
  obtain ⟨e,pe,ge⟩ := pc.branch (op := op1b1 h.wide) 0x1bd 0x1b3 3
    (pinned1b1 h.wide) pc.ip rfl rfl
  have fit := a.fits
  have pos := a.positive
  rw [CoreTransfer.cond,condHolds_3,st,Refine.cmpSpec_CF,room,keep 2 (by decide),a.count,
    decide_eq_false (by omega)] at pe
  change Http.Cpu.Path s e 0x1bd at pe
  obtain ⟨f,pf,gf,ef⟩ := pe.plain (op := op1bd h.wide) 0x1c0
    (pinned1bd h.wide) pe.ip rfl rfl
  have z : (CoreTransfer.status f).ZF = ((gpr e 2 &&& gpr e 2) == 0) := ef.flags.2.2.2.1
  obtain ⟨t,pt,gt⟩ := pf.branch (op := op1c0 h.wide) 0x1e0 0x1c2 4
    (pinned1c0 h.wide) pf.ip rfl rfl
  have ne : gpr s 2 ≠ 0 := by
    intro eq
    have c := a.count
    rw [eq] at c
    exact Nat.ne_of_lt pos c
  rw [CoreTransfer.cond,condHolds_4,z,BitVec.and_self,ge,gc,keep 2 (by decide),
    beq_eq_false_iff_ne.mpr ne] at pt
  exact ⟨t,pt,by rw [gt,gf,ge,gc,val],fun j hj => by rw [gt,gf,ge,gc]; exact keep j hj⟩

end JobChannel.HTTPS.Agent.ServiceElf.Buffer
