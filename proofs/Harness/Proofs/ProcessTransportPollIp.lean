import X86Proofs.Refine.Lemma.Norm
import Harness.Proofs.ProcessTransportPollOps
import Harness.Proofs.ProcessTransportCertStore
import Harness.Proofs.ProcessTransportCursorAccess

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192

namespace JobChannel.HTTPS.Agent.ServiceElf.Transport.Poll
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open ServiceElf.Ops Http.Cpu

variable {σ : Type} [PhysicalMemory σ] [Bindings]
    [trans : Translate_Linear_To_Physical.Semantics σ]
    [event : Handle_Vectored_Event.Semantics σ] [MemoryModel σ]
    [DataModel σ] {s t : X86.State σ}

structure IpSize (s : X86.State σ) : Prop where
  offset : (gpr s 1).toNat ≤ 60
  total : (gpr s 12).toNat ≤ 65535
  room : (gpr s 1).toNat + 20 ≤ (gpr s 12).toNat

theorem ipSize (p : At s 0x825) (access : GlobalAccess s) :
    ∃ t, (CertPath s t 0x9aa ∨ CertPath s t 0x85e ∧ IpSize t) ∧
      Keep s t [0,1,2,12] := by
  obtain ⟨a,pa,ga⟩ := (CertPath.start p).edit (op := op825 p.wide) 0x828 1 _
    (pinned825 p.wide) p.ip rfl rfl
  obtain ⟨b,pb,gb⟩ := pa.edit (op := op828 p.wide) 0x82b 1
    ((dword a 1 &&& 60).setWidth 64) (pinned828 p.wide) pa.ip rfl rfl
  obtain ⟨c,pc,gc,_⟩ := pb.plain (op := op82b p.wide) 0x82e
    (pinned82b p.wide) pb.ip rfl rfl
  obtain ⟨d,pd,gd⟩ := pc.branch (op := op82e p.wide) 0x9aa 0x834 2
    (pinned82e p.wide) pc.ip rfl rfl
  have kd : Keep s d [0,1,2,12] := by
    intro r free
    have ne : r ≠ 1 := by intro eq; subst r; exact free (by decide)
    rw [gd,gc,gb,ga]
    simp only [setReg,ne,ite_false]
  split at pd
  · exact ⟨d,.inl pd,kd⟩
  obtain ⟨e,pe,ge⟩ := pd.edit (op := op834 p.wide) 0x83b 2 _
    (pinned834 p.wide) ⟨pd.ip,(access.same pd.mem).read (x := 0x10005f920) (by decide)⟩ rfl rfl
  obtain ⟨f,pf,gf⟩ := pe.edit (op := op83b p.wide) 0x83f 2 _
    (pinned83b p.wide) pe.ip rfl rfl
  obtain ⟨g,pg,gg⟩ := pf.edit (op := op83f p.wide) 0x843 12
    (((gpr f 2).setWidth 16).setWidth 64) (pinned83f p.wide) pf.ip rfl rfl
  obtain ⟨h,ph,gh⟩ := pg.edit (op := op843 p.wide) 0x848 2 _
    (pinned843 p.wide) pg.ip rfl rfl
  obtain ⟨i,pi,gi,_⟩ := ph.plain (op := op848 p.wide) 0x84b
    (pinned848 p.wide) ph.ip rfl rfl
  obtain ⟨j,pj,gj⟩ := pi.branch (op := op84b p.wide) 0x9aa 0x851 7
    (pinned84b p.wide) pi.ip rfl rfl
  have kj : Keep s j [0,1,2,12] := by
    intro r free
    simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at free
    rw [gj,gi,gh,gg,gf,ge]
    simp only [setReg,free.2.2.1,free.2.2.2,ite_false]
    exact kd r (by simpa using free)
  split at pj
  · exact ⟨j,.inl pj,kj⟩
  have off : (gpr j 1).toNat ≤ 60 := by
    rw [gj,gi,gh,gg,gf,ge,gd,gc,gb]
    change ((dword a 1 &&& 60).setWidth 64).toNat ≤ 60
    rw [BitVec.toNat_setWidth,BitVec.toNat_and]
    exact Nat.le_trans (Nat.mod_le _ _) Nat.and_le_right
  have size : (gpr j 12).toNat ≤ 65535 := by
    rw [gj,gi,gh,gg]
    change (((gpr f 2).setWidth 16).setWidth 64).toNat ≤ _
    rw [BitVec.toNat_setWidth]
    have := ((gpr f 2).setWidth 16).isLt
    omega
  obtain ⟨k,pk,gk⟩ := pj.edit (op := op851 p.wide) 0x855 0
    (gpr j 1 + 20) (pinned851 p.wide) pj.ip rfl rfl
  obtain ⟨l,pl,gl,el⟩ := pk.plain (op := op855 p.wide) 0x858
    (pinned855 p.wide) pk.ip rfl rfl
  obtain ⟨t,pt,gt⟩ := pl.branch (op := op858 p.wide) 0x9aa 0x85e 7
    (pinned858 p.wide) pl.ip rfl rfl
  have above : cond l 7 = !decide ((gpr j 1).toNat + 20 ≤ (gpr j 12).toNat) := by
    have flags : CoreTransfer.status l = cmpSpec (gpr k 0) (gpr k 12) := sameFlags el.flags
    rw [CoreTransfer.cond,condHolds_7,flags,Refine.cmpSpec_CF,cmpSpec_ZF,
      Refine.toNat_lt_or_beq,gk]
    change (!decide ((gpr j 1 + 20#64).toNat ≤ (gpr j 12).toNat)) = _
    rw [BitVec.toNat_add_of_lt (by change (gpr j 1).toNat + 20 < 2^64; omega)]
    rfl
  rw [above] at pt
  refine ⟨t,?_,?_⟩
  · by_cases fits : (gpr j 1).toNat + 20 ≤ (gpr j 12).toNat
    · rw [decide_eq_true fits] at pt
      exact .inr ⟨pt,by constructor <;> rw [gt,gl,gk] <;> first | exact off | exact size | exact fits⟩
    · rw [decide_eq_false fits] at pt
      exact .inl pt
  · intro r free
    have ne : r ≠ 0 := by intro eq; subst r; exact free (by decide)
    rw [gt,gl,gk,setReg,ite_eq_right ne]
    exact kj r free

end JobChannel.HTTPS.Agent.ServiceElf.Transport.Poll
