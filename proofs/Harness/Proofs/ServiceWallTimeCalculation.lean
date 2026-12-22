import Harness.Proofs.ServiceWallTimeProtected

set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 2400000
set_option backward.isDefEq.lazyWhnfCore true

namespace JobChannel.HTTPS.Agent.ServiceElf.Transport.WallTime
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open ServiceElf.Ops Http.Cpu Secure
open Secure.Wall (checked bad mask sampled seconds Output)

variable {σ : Type} [PhysicalMemory σ] [Bindings]
    [trans : Translate_Linear_To_Physical.Semantics σ]
    [event : Handle_Vectored_Event.Semantics σ] [MemoryModel σ]
    [DataModel σ] {s t u root : X86.State σ} {i j k n : Nat}
    {vs : List Word} {v a ra x : Word} {value : Clock.Reading}

private theorem bounds (p : At s 0xfa8) (first : DataReadable s (gpr s 14) 8)
    (second : DataReadable s (gpr s 14+8) 8) :
    ∃ t, ProtectedPath s t 0xfe4 ∧ Keep s t [0,1,2,6,7] ∧ gpr t 1 = gpr s 0 ∧
      gpr t 7 = checked (memLoad s.external (gpr s 14) 64) (memLoad s.external (gpr s 14+8) 64) := by
  obtain ⟨a,pa,ga⟩ := (ProtectedPath.start p).edit (op := opfa8 p.wide) 0xfab 1 (gpr s 0)
    (pinnedfa8 p.wide) p.ip rfl rfl
  obtain ⟨b,pb,gb⟩ := pa.edit (op := opfab p.wide) 0xfae 0 (memLoad a.external (gpr a 14 + 0#64) 64)
    (pinnedfab p.wide) ⟨pa.ip,by change DataReadable a (gpr a 14 + 0#64) 8; rw [BitVec.add_zero,ga]; exact first.of_external_eq pa.mem⟩ rfl rfl
  obtain ⟨c,pc,gc⟩ := pb.edit (op := opfae p.wide) 0xfb1 2 (gpr b 0)
    (pinnedfae p.wide) pb.ip rfl rfl
  obtain ⟨d,pd,gd⟩ := pc.edit (op := opfb1 p.wide) 0xfb5 2 (gpr c 2 >>> 8)
    (pinnedfb1 p.wide) pc.ip rfl rfl
  obtain ⟨e,pe,ge,ee⟩ := pd.plain (op := opfb5 p.wide) 0xfbd
    (pinnedfb5 p.wide) ⟨pd.ip,by change DataReadable d (gpr d 14+8) 8; rw [gd,gc,gb,ga]; exact second.of_external_eq pd.mem⟩ rfl rfl
  obtain ⟨f,pf,gf,ef⟩ := ProtectedPath.editEffect (op := opfbd p.wide) pe 0xfc4 6 bad
    (pinnedfbd p.wide) pe.ip rfl rfl
  obtain ⟨g,pg,gg,eg⟩ := ProtectedPath.editEffect (op := opfc4 p.wide) pf 0xfcb 7 bad
    (pinnedfc4 p.wide) pf.ip rfl rfl
  let sec := memLoad s.external (gpr s 14) 64
  let ns := memLoad s.external (gpr s 14 + 8) 64
  have eq : gpr b 0 = sec := by rw [gb,BitVec.add_zero,ga,pa.mem]; rfl
  have fg : cond g 2 = decide (ns.toNat < 1000000000) := by
    have sg : CoreTransfer.status g = CoreTransfer.status f :=
      eg.agrees.agree .flags (by change _ ∉ [Component.reg 7,.rip]; decide) rfl
    have sf : CoreTransfer.status f = CoreTransfer.status e :=
      ef.agrees.agree .flags (by change _ ∉ [Component.reg 6,.rip]; decide) rfl
    have se : CoreTransfer.status e = cmpSpec (memLoad d.external (gpr d 14+8) 64) 1000000000 :=
      sameFlags ee.flags
    rw [CoreTransfer.cond,condHolds_2,sg,sf,se,Refine.cmpSpec_CF,pd.mem,gd,gc,gb,ga]; rfl
  obtain ⟨h,ph,gh⟩ := pg.edit (op := opfcb p.wide) 0xfcf 7
    (if cond g 2 then gpr g 0 else gpr g 7) (pinnedfcb p.wide) pg.ip rfl rfl
  obtain ⟨l,pl,gl,el⟩ := ph.plain (op := opfcf p.wide) 0xfd6
    (pinnedfcf p.wide) ph.ip rfl rfl
  have fl : cond l 3 = !decide (sec.toNat < 4102444800) := by
    have sl : CoreTransfer.status l = cmpSpec (gpr h 2) 0xf48657 := sameFlags el.flags
    have v : gpr h 2 = sec >>> 8 := by rw [gh,gg,gf,ge,gd,gc,eq]; rfl
    rw [CoreTransfer.cond,condHolds_3,sl,Refine.cmpSpec_CF,v,BitVec.toNat_ushiftRight,
      Nat.shiftRight_eq_div_pow,show (0xf48657 : Word).toNat = 16025175 by rfl]
    have bound : sec.toNat / 2^8 < 16025175 ↔ sec.toNat < 4102444800 := by omega
    simp only [bound]
  obtain ⟨m,pm,gm⟩ := pl.edit (op := opfd6 p.wide) 0xfda 7
    (if cond l 3 then gpr l 6 else gpr l 7) (pinnedfd6 p.wide) pl.ip rfl rfl
  obtain ⟨q,pq,gq,eq'⟩ := pm.plain (op := opfda p.wide) 0xfe0
    (pinnedfda p.wide) pm.ip rfl rfl
  have fq : cond q 2 = decide (sec.toNat < 1735689600) := by
    have sq : CoreTransfer.status q = cmpSpec (gpr m 0) 1735689600 := sameFlags eq'.flags
    have v : gpr m 0 = sec := by rw [gm,gl,gh,gg,gf,ge,gd,gc]; exact eq
    rw [CoreTransfer.cond,condHolds_2,sq,Refine.cmpSpec_CF,v]; rfl
  obtain ⟨t,pt,gt⟩ := pq.edit (op := opfe0 p.wide) 0xfe4 7
    (if cond q 2 then gpr q 6 else gpr q 7) (pinnedfe0 p.wide) pq.ip rfl rfl
  refine ⟨t,pt,?_,by rw [gt,gq,gm,gl,gh,gg,gf,ge,gd,gc,gb,ga]; rfl,?_⟩
  · intro j hj
    simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at hj
    simp only [gt,gq,gm,gl,gh,gg,gf,ge,gd,gc,gb,ga,setReg,hj.1,hj.2.1,hj.2.2.1,
      hj.2.2.2.1,hj.2.2.2.2,ite_false]
  have v : gpr g 0 = sec := by rw [gg,gf,ge,gd,gc]; exact eq
  have hval : gpr h 7 = if ns.toNat < 1000000000 then sec else bad := by
    rw [gh,fg,v]
    change (if decide _ then sec else gpr g 7) = _
    simp only [gg,decide_eq_true_eq]; rfl
  rw [gt,fq,gq,gm,fl,gl,hval]
  have six : gpr h 6 = bad := by rw [gh,gg,gf]; rfl
  simp only [setReg,ite_true,show (6 : Reg) ≠ 7 by decide,ite_false,six,decide_eq_true_eq]
  rfl

theorem calculate (p : At s 0xfa8) (first : DataReadable s (gpr s 14) 8)
    (second : DataReadable s (gpr s 14+8) 8)
    (sample : Clock.Sampled (gpr s 14) s value) :
    ∃ t, ProtectedPath s t (if gpr s 3 == 0 then 0xff7 else 0xff4) ∧
      Keep s t [0,1,2,6,7] ∧ gpr t 0 = seconds value := by
  obtain ⟨a,pa,ka,v,r⟩ := bounds p first second
  obtain ⟨b,pb,gb⟩ := pa.edit (op := opfe4 p.wide) 0xfe6 0
    ((dword a 0 ^^^ dword a 0).setWidth 64) (pinnedfe4 p.wide) pa.ip rfl rfl
  obtain ⟨c,pc,gc,ec⟩ := ProtectedPath.editEffect (op := opfe6 p.wide) pb 0xfe9 1 (-(gpr b 1))
    (pinnedfe6 p.wide) pb.ip rfl rfl
  have carry : (CoreTransfer.status c).CF = decide (gpr s 0 ≠ 0) := by
    have f : (CoreTransfer.status c).CF = decide (gpr b 1 ≠ 0) := ec.flags.1
    have eq : gpr b 1 = gpr s 0 := by rw [gb]; exact v
    rw [f,eq]
  obtain ⟨d,pd,gd⟩ := pc.edit (op := opfe9 p.wide) 0xfec 0
    (gpr c 0 - (gpr c 0 + BitVec.ofNat 64 (CoreTransfer.status c).CF.toNat))
    (pinnedfe9 p.wide) pc.ip rfl rfl
  obtain ⟨e,pe,ge⟩ := pd.edit (op := opfec p.wide) 0xfef 0
    (gpr d 0 ||| gpr d 7) (pinnedfec p.wide) pd.ip rfl rfl
  obtain ⟨f,pf,gf,ef⟩ := pe.plain (op := opfef p.wide) 0xff2
    (pinnedfef p.wide) pe.ip rfl rfl
  obtain ⟨t,pt,gt⟩ := pf.branch (op := opff2 p.wide) 0xff7 0xff4 4
    (pinnedff2 p.wide) pf.ip rfl rfl
  have condEq : cond f 4 = (gpr s 3 == 0) := by
    have z : (CoreTransfer.status f).ZF = ((gpr e 3 &&& gpr e 3) == 0) := ef.flags.2.2.2.1
    have old : gpr e 3 = gpr s 3 := by rw [ge,gd,gc,gb]; exact ka 3 (by decide)
    rw [CoreTransfer.cond,condHolds_4,z,BitVec.and_self,old]
  rw [condEq] at pt
  refine ⟨t,pt,?_,?_⟩
  · intro j hj
    have h := ka j hj
    simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at hj
    simp only [gt,gf,ge,gd,gc,gb,setReg,hj.1,hj.2.1,ite_false,h]
  · have zero : gpr c 0 = 0 := by rw [gc,gb,BitVec.xor_self]; rfl
    have old : gpr d 7 = gpr a 7 := by rw [gd,gc,gb]; rfl
    rw [gt,gf,ge]
    change gpr d 0 ||| gpr d 7 = _
    rw [old,r,gd,zero,carry]
    exact (mask _ _).trans (sampled sample)

variable [Separate σ]

theorem save (p : At s (if x == 0 then 0xff7 else 0xff4))
    (arg : gpr s 3 = x) (room : x ≠ 0 → DataWritable s x 8 ∧ Launch.Machine.textEnd ≤ x.toNat) :
    ∃ t, At t 0xff7 ∧ CertWalk s t ∧ (x = 0 → ProtectedWalk s t) ∧
      gpr t = gpr s ∧ Output s t x (gpr s 0) := by
  by_cases eq : x = 0
  · rw [eq] at p
    exact ⟨s,p,.nil _,fun _ => .nil _,rfl,.still rfl,fun _ => rfl,fun ne => (ne eq).elim⟩
  rw [beq_eq_false_iff_ne.mpr eq] at p
  obtain ⟨w,low⟩ := room eq
  obtain ⟨t,st,ready,e,m⟩ := Ops.advance (i := opff4 p.wide) (pinnedff4 p.wide) p.mapped p.ready
    ⟨p.ip,by change DataWritable s (gpr s 3 + 0#64) 8; rw [BitVec.add_zero,arg]; exact w⟩
  have wr : ((opff4 p.wide).effect s).writes = [⟨.mem x,gpr s 0⟩] := by
    have eq : gpr s 3 + 0#64 = x := by rw [BitVec.add_zero,arg]
    rw [← eq]; rfl
  have step := CertStep.ofStep p (opff4 p.wide)
    ⟨p.ip,by change DataWritable s (gpr s 3 + 0#64) 8; rw [BitVec.add_zero,arg]; exact w⟩
    (pinnedff4 p.wide) (by decide) (by rw [show t.RIP = pcAt 0xff7 from e.rip]; decide) st
  rw [wr] at m
  have mem : t.external = memStore s.external x (gpr s 0) :=
    m.trans (Binary.storeResult s 0 0 (fun _ => x) (fun _ => gpr s 0))
  have ch : Binary.Change s t x.toNat (x.toNat+8) := Binary.store mem
    (Nat.le_trans w.low MemoryLayout.limit_le)
  have map := ch.mapped p.mapped (Nat.le_trans (by rw [ServiceElf.address,ServiceElf.width]; decide)
    low) (Nat.le_of_lt x.isLt)
  refine ⟨t,⟨map,ready,p.wide,e.rip⟩,
    .one step,fun null => (eq null).elim,?_,ch,fun bad => (eq bad).elim,?_⟩
  · exact funext fun j => e.agrees.agree (.reg j) (by cases f : ((opff4 p.wide).effect s).flags <;> simp [Effect.components,wr,f]) rfl
  · intro _
    rw [mem]; exact memLoad_memStore_of_accessible _ _ (by decide) (by decide) _ w.mem w.low

end JobChannel.HTTPS.Agent.ServiceElf.Transport.WallTime
