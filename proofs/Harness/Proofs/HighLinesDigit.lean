import Harness.Proofs.HighLinesGuard
import Harness.Proofs.ServiceHttpDigit

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxHeartbeats 3000000
set_option maxRecDepth 8192

namespace JobChannel.HTTPS.Agent.ServiceElf.Http.Cpu.HighLinesMachine
attribute [local instance] Transport.SiteScope.noFill
open Transport (ProtectedPath ProtectedWalk CertStep CertWalk SafeReturn)
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open ServiceElf.Ops
open ToolsArgs (CStringAt)
open Ulib (cMove cNext cByte)

variable {σ : Type} [PhysicalMemory σ] [Bindings]
    [trans : Translate_Linear_To_Physical.Semantics σ]
    [event : Handle_Vectored_Event.Semantics σ] [MemoryModel σ]
    {s t u : X86.State σ} {x : UInt8} {ys : Bytes}

theorem lowerInSize (h : At s 0x22dd) (b : octet s 0 = x.toBitVec) :
    ∃ t, ProtectedPath s t 0x22ec ∧ Keep s t [0,2,6] ∧ gpr t 6 = (sx (lower x)).setWidth 64 := by
  obtain ⟨a,pa,ga⟩ := (ProtectedPath.start h).edit (op := op22dd h.wide) 0x22e0 0
    (((octet s 0).signExtend 32).setWidth 64) (pinned22dd h.wide) h.ip rfl rfl
  obtain ⟨c,pc,gc⟩ := pa.edit (op := op22e0 h.wide) 0x22e3 2
    (((gpr a 0 + (-65#64)).setWidth 32).setWidth 64) (pinned22e0 h.wide) pa.ip rfl rfl
  obtain ⟨d,pd,gd⟩ := pc.edit (op := op22e3 h.wide) 0x22e6 6
    (((gpr c 0 + 32).setWidth 32).setWidth 64) (pinned22e3 h.wide) pc.ip rfl rfl
  obtain ⟨e,pe,ge,flags⟩ := pd.plain (op := op22e6 h.wide) 0x22e9
    (pinned22e6 h.wide) pd.ip rfl rfl
  obtain ⟨t,pt,gt⟩ := pe.edit (op := op22e9 h.wide) 0x22ec 6
    ((if cond e 3 then dword e 0 else dword e 6).setWidth 64) (pinned22e9 h.wide) pe.ip rfl rfl
  have f : CoreTransfer.status e = cmpSpec (dword d 2) 26 := sameFlags flags.flags
  have aa : gpr a 0 = (sx x).setWidth 64 := by rw [ga,b]; rfl
  have cc : gpr c 0 = (sx x).setWidth 64 := by rw [gc]; exact aa
  have ecx : dword d 2 = ((sx x).setWidth 64 + (-65#64)).setWidth 32 := by
    rw [dword,gd,gc,aa]; exact low32 _
  have eax : dword e 0 = sx x := by
    rw [dword,ge,gd]
    change (gpr c 0).setWidth 32 = _
    rw [cc,low32]
  have edx : dword e 6 = ((sx x).setWidth 64 + 32).setWidth 32 := by
    rw [dword,ge,gd,cc]; exact low32 _
  refine ⟨t,pt,?_,?_⟩
  · intro j off
    simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at off
    rw [gt,ge,gd,gc,ga]
    simp only [setReg,ite_eq_right off.1,ite_eq_right off.2.1,ite_eq_right off.2.2]
  · rw [gt,CoreTransfer.cond,condHolds_3,f,Refine.cmpSpec_CF,ecx,eax,edx]
    rw [← lowerExact]; rfl

theorem digitMachine (h : At s 0x22ec) (ecx : dword s 1 = 16)
    (v : gpr s 6 = (sx (lower x)).setWidth 64) :
    ∃ t, ProtectedPath s t 0x2301 ∧ Keep s t [0,2,6] ∧ (dword t 6).toNat = digitValue x := by
  obtain ⟨a,pa,ga⟩ := (ProtectedPath.start h).edit (op := op22ec h.wide) 0x22ef 0
    (((gpr s 6 + (-48#64)).setWidth 32).setWidth 64) (pinned22ec h.wide) h.ip rfl rfl
  obtain ⟨b,pb,gb⟩ := pa.edit (op := op22ef h.wide) 0x22f2 2
    (((gpr a 6 + (-97#64)).setWidth 32).setWidth 64) (pinned22ef h.wide) pa.ip rfl rfl
  obtain ⟨c,pc,gc⟩ := pb.edit (op := op22f2 h.wide) 0x22f5 6
    ((dword b 6 + (-87#32)).setWidth 64) (pinned22f2 h.wide) pb.ip rfl rfl
  obtain ⟨d,pd,gd,e⟩ := pc.plain (op := op22f5 h.wide) 0x22f8
    (pinned22f5 h.wide) pc.ip rfl rfl
  obtain ⟨f,pf,gf⟩ := pd.edit (op := op22f8 h.wide) 0x22fb 6
    ((if cond d 3 then dword d 1 else dword d 6).setWidth 64) (pinned22f8 h.wide) pd.ip rfl rfl
  obtain ⟨g,pg,gg,l⟩ := pf.plain (op := op22fb h.wide) 0x22fe
    (pinned22fb h.wide) pf.ip rfl rfl
  obtain ⟨t,pt,gt⟩ := pg.edit (op := op22fe h.wide) 0x2301 6
    ((if cond g 2 then dword g 0 else dword g 6).setWidth 64) (pinned22fe h.wide) pg.ip rfl rfl
  have hex : CoreTransfer.status d = cmpSpec (dword c 2) 6 := sameFlags e.flags
  have dec : CoreTransfer.status g = cmpSpec (dword f 0) 10 := sameFlags l.flags
  have av : gpr a 6 = gpr s 6 := by rw [ga]; rfl
  have bv : dword b 6 = sx (lower x) := by
    rw [dword,gb]
    change (gpr a 6).setWidth 32 = _
    rw [av,v,low32]
  have edx : dword c 2 = (gpr s 6 + (-97#64)).setWidth 32 := by
    rw [dword,gc,gb,av]; exact low32 _
  have esi : dword d 6 = sx (lower x) + (-87#32) := by rw [dword,gd,gc,bv]; exact low32 _
  have cx : dword d 1 = 16 := by rw [dword,gd,gc,gb,ga]; exact ecx
  have eax : dword f 0 = (gpr s 6 + (-48#64)).setWidth 32 := by
    rw [dword,gf,gd,gc,gb,ga]; exact low32 _
  have copy : dword g 0 = dword f 0 := by rw [dword,gg]; rfl
  have hexVal : dword g 6 = if cond d 3 then dword d 1 else dword d 6 := by
    rw [dword,gg,gf]; exact low32 _
  refine ⟨t,pt,?_,?_⟩
  · intro j off
    simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at off
    rw [gt,gg,gf,gd,gc,gb,ga]
    simp only [setReg,ite_eq_right off.1,ite_eq_right off.2.1,ite_eq_right off.2.2]
  · have ax : dword t 6 = if cond g 2 then dword g 0 else dword g 6 := by
      rw [dword,gt]; exact low32 _
    rw [ax,copy,hexVal,CoreTransfer.cond,condHolds_2,dec,Refine.cmpSpec_CF,
      CoreTransfer.cond,condHolds_3,hex,Refine.cmpSpec_CF,edx,eax,cx,esi,v]
    exact digitExact x

variable [DataModel σ]

theorem radixGuard (h : At s 0x22dd) (b : octet s 0 = x.toBitVec) (ecx : dword s 1 = 16) :
    ∃ t, ProtectedPath s t (if digitValue x ≥ (dword s 14).toNat then 0x2336 else 0x2306) ∧
      Keep s t [0,2,6] ∧ (dword t 6).toNat = digitValue x := by
  obtain ⟨a,pa,ka,v⟩ := lowerInSize h b
  obtain ⟨b,pb,kb,val⟩ := digitMachine pa.toAt ((ka.dword _ (by decide)).trans ecx) v
  obtain ⟨c,pc,gc,e⟩ := pb.plain (op := op2301 h.wide) 0x2304
    (pinned2301 h.wide) pb.ip rfl rfl
  obtain ⟨t,pt,gt⟩ := pc.branch (op := op2304 h.wide) 0x2336 0x2306 3
    (pinned2304 h.wide) pc.ip rfl rfl
  have cmp : CoreTransfer.status c = cmpSpec (dword b 6) (dword b 14) := sameFlags e.flags
  rw [CoreTransfer.cond,condHolds_3,cmp,Refine.cmpSpec_CF,val,kb.dword 14 (by decide),
    ka.dword 14 (by decide)] at pt
  refine ⟨t,?_,?_,by rw [dword,gt,gc]; exact val⟩
  · by_cases lt : digitValue x < (dword s 14).toNat
    · rw [decide_eq_true lt] at pt
      rw [ite_eq_right (by omega : ¬digitValue x ≥ (dword s 14).toNat)]
      exact pa.join pt
    · rw [decide_eq_false lt] at pt
      rw [ite_eq_left (by omega : digitValue x ≥ (dword s 14).toNat)]
      exact pa.join pt
  intro r off
  rw [gt,gc,kb r off,ka r off]

end JobChannel.HTTPS.Agent.ServiceElf.Http.Cpu.HighLinesMachine
