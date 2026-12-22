import Harness.Proofs.Transport.ReceiveRoutineEdges

set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 2000000
set_option backward.isDefEq.lazyWhnfCore true

namespace JobChannel.HTTPS.Agent.ServiceElf.Transport.RecvBlock.Routine
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open ServiceElf.Ops Http.Cpu Secure Bio
open scoped JobChannel.Startup.Virtual JobChannel.Broker.Linked.Binary.Slot3

variable {s t root : Slot.CPU} {n i j : Nat} {vs : List Word} {ra : Word}

theorem deadline (p : Launch.Machine.Frame s 0x1697 n vs) (m : GlobalAccess s) :
    ∃ t, ((ReadPath s t 0x16f8 ∧ gpr t 0 = 0xffff9800) ∨
      ReadPath s t 0x16be) ∧ Keep s t [0,1,2] := by
  obtain ⟨a,pa,ga⟩ := (ReadPath.start (Bio.atFrame p)).edit (op := op1697 p.wide) 0x169a 2 (gpr s 0)
    (pinned1697 p.wide) p.rip rfl rfl
  obtain ⟨b,pb,gb⟩ := pa.edit (op := op169a p.wide) 0x16a1 0
    (memLoad a.external deadlineAddr 64)
    (pinned169a p.wide) ⟨pa.ip,(m.read (x := deadlineAddr) (n := 8) (by decide)).of_external_eq pa.mem⟩ rfl rfl
  obtain ⟨c,pc,gc⟩ := pb.edit (op := op16a1 p.wide) 0x16a8 1
    (memLoad b.external finishByAddr 64)
    (pinned16a1 p.wide) ⟨pb.ip,(m.read (x := finishByAddr) (n := 8) (by decide)).of_external_eq pb.mem⟩ rfl rfl
  obtain ⟨d,pd,gd,_⟩ := pc.plain (op := op16a8 p.wide) 0x16ab (pinned16a8 p.wide)
    pc.ip rfl rfl
  obtain ⟨e,pe,ge⟩ := pd.edit (op := op16ab p.wide) 0x16af 1
    (if CoreTransfer.cond d 2 then gpr d 0 else gpr d 1)
    (pinned16ab p.wide) pd.ip rfl rfl
  obtain ⟨f,pf,gf⟩ := pe.edit (op := op16af p.wide) 0x16b4 0 0xffff9800
    (pinned16af p.wide) pe.ip rfl rfl
  obtain ⟨g,pg,gg,_⟩ := pf.plain (op := op16b4 p.wide) 0x16b7 (pinned16b4 p.wide) pf.ip rfl rfl
  obtain ⟨h,ph,gh⟩ := pg.branch (op := op16b7 p.wide) 0x16f8 0x16b9 4
    (pinned16b7 p.wide) pg.ip rfl rfl
  have k : Keep s h [0,1,2] := by
    intro j free
    simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at free
    rw [gh,gg,gf,ge,gd,gc,gb,ga]
    simp only [setReg,free.1,free.2.1,free.2.2,ite_false]
  have err : gpr h 0 = 0xffff9800 := by rw [gh,gg,gf]; rfl
  split at ph
  · exact ⟨h,.inl ⟨ph,err⟩,k⟩
  obtain ⟨j,pj,gj⟩ := ph.edit (op := op16b9 p.wide) 0x16bc 1 (gpr h 1 - gpr h 2)
    (pinned16b9 p.wide) ph.ip rfl rfl
  obtain ⟨t,pt,gt⟩ := pj.branch (op := op16bc p.wide) 0x16f8 0x16be 6
    (pinned16bc p.wide) pj.ip rfl rfl
  refine ⟨t,?_,?_⟩
  · split at pt
    · exact .inl ⟨pt,by rw [gt,gj]; exact err⟩
    · exact .inr pt
  intro r free
  have ne : r ≠ 1 := fun h => free (by simp [h])
  rw [gt,gj,setReg,ite_eq_right ne,k r free]

theorem prepare (p : At s 0x16be) :
    ∃ t, ReadPath s t 0x16df ∧ gpr t 7 = gpr s 14 ∧ gpr t 6 = gpr s 3 ∧
      Keep s t [0,1,2,6,7] := by
  obtain ⟨a,pa,ga⟩ := (ReadPath.start p).edit (op := op16be p.wide) 0x16c5 1 (gpr s 1 + 999999)
    (pinned16be p.wide) p.ip rfl rfl
  obtain ⟨b,pb,gb⟩ := pa.edit (op := op16c5 p.wide) 0x16cf 2 0x431bde82d7b634db
    (pinned16c5 p.wide) pa.ip rfl rfl
  obtain ⟨c,pc,gc⟩ := pb.edit (op := op16cf p.wide) 0x16d2 0 (gpr b 1)
    (pinned16cf p.wide) pb.ip rfl rfl
  obtain ⟨d,sd,rd,ed,md⟩ := Ops.advance (i := op16d2 p.wide) (pinned16d2 p.wide)
    pc.mapped pc.ready pc.ip
  have pd : ReadPath s d 0x16d5 := pc.next
    (.ofStep pc.toAt (op16d2 p.wide) pc.ip (pinned16d2 p.wide) (by decide)
      (by rw [show d.RIP = pcAt 0x16d5 from ed.rip]; decide) sd) rd ed.rip md
  have kd : Keep c d [0,2] := by
    intro j free
    exact ed.agrees.agree (.reg j) (by
      change _ ∉ [Component.reg 0,.reg 2,.flags,.rip]; simpa using free) rfl
  obtain ⟨e,pe,ge⟩ := pd.edit (op := op16d5 p.wide) 0x16d9 2 (gpr d 2 >>> 18)
    (pinned16d5 p.wide) pd.ip rfl rfl
  obtain ⟨f,pf,gf⟩ := pe.edit (op := op16d9 p.wide) 0x16dc 7 (gpr e 14)
    (pinned16d9 p.wide) pe.ip rfl rfl
  obtain ⟨t,pt,gt⟩ := pf.edit (op := op16dc p.wide) 0x16df 6 (gpr f 3)
    (pinned16dc p.wide) pf.ip rfl rfl
  have ke : Keep s e [0,1,2] := by
    intro r free
    have ok : ∀ r : Reg, r ∉ ([0,1,2] : List Reg) →
        r ≠ 0 ∧ r ≠ 1 ∧ r ≠ 2 ∧ r ∉ ([0,2] : List Reg) := by decide
    obtain ⟨n0,n1,n2,k⟩ := ok r free
    rw [ge,setReg,ite_eq_right n2,kd r k,gc,gb,ga]
    simp only [setReg,n0,n1,n2,ite_false]
  refine ⟨t,pt,?_,?_,?_⟩
  · rw [gt,gf]; exact ke 14 (by decide)
  · rw [gt,gf]; exact ke 3 (by decide)
  intro r free
  have ok : ∀ r : Reg, r ∉ ([0,1,2,6,7] : List Reg) →
      r ≠ 6 ∧ r ≠ 7 ∧ r ∉ ([0,1,2] : List Reg) := by decide
  obtain ⟨n6,n7,k⟩ := ok r free
  rw [gt,gf,setReg,ite_eq_right n6,setReg,ite_eq_right n7,ke r k]

theorem checkCount (p : At s 0x16e4) :
    ∃ t, ReadPath s t 0x16f8 ∧ Keep s t [0,1,2] := by
  obtain ⟨a,pa,ga⟩ := (ReadPath.start p).edit (op := op16e4 p.wide) 0x16e7 1 (gpr s 0)
    (pinned16e4 p.wide) p.ip rfl rfl
  obtain ⟨b,pb,gb,_⟩ := pa.plain (op := op16e7 p.wide) 0x16ea (pinned16e7 p.wide)
    pa.ip rfl rfl
  obtain ⟨c,pc,gc⟩ := pb.edit (op := op16ea p.wide) 0x16ef 2 0xffff9800
    (pinned16ea p.wide) pb.ip rfl rfl
  obtain ⟨d,pd,gd⟩ := pc.edit (op := op16ef p.wide) 0x16f2 0
    ((if CoreTransfer.cond c 7 then dword c 2 else dword c 0).setWidth 64)
    (pinned16ef p.wide) pc.ip rfl rfl
  obtain ⟨e,pe,ge,_⟩ := pd.plain (op := op16f2 p.wide) 0x16f5 (pinned16f2 p.wide)
    pd.ip rfl rfl
  obtain ⟨t,pt,gt⟩ := pe.edit (op := op16f5 p.wide) 0x16f8 0
    ((if CoreTransfer.cond e 8 then dword e 2 else dword e 0).setWidth 64)
    (pinned16f5 p.wide) pe.ip rfl rfl
  refine ⟨t,pt,?_⟩
  intro r free
  simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at free
  rw [gt,ge,gd,gc,gb,ga]
  simp only [setReg,free.1,free.2.1,free.2.2,ite_false]

end JobChannel.HTTPS.Agent.ServiceElf.Transport.RecvBlock.Routine
