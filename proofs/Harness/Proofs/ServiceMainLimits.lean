import Harness.Proofs.ServiceMainParse

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxRecDepth 8192
set_option maxHeartbeats 1500000

namespace JobChannel.HTTPS.Agent.ServiceElf.Code
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open JobChannel.Startup JobChannel.Gate
open JobChannel.CoreTransfer hiding Path
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open ServiceElf.Ops
open ServiceElf.Http.Cpu
variable {σ : Type} [PhysicalMemory σ] [Bindings]
  [translation : Translate_Linear_To_Physical.Semantics σ]
  [events : Handle_Vectored_Event.Semantics σ] [MemoryModel σ]
  {s t u origin : X86.State σ} {i j : Nat}
open ToolsArgs (Instruction)
variable [DataModel σ] {root : X86.State σ} {op : Instruction σ}

omit [DataModel σ] in
theorem editFlags (h : Path root s i) (next : Nat) (d : Reg) (v : Word)
    (pin : Slice ServiceElf.image op.off op.raw) (pre : op.pre s)
    (dst : (op.effect s).rip = pcAt next)
    (put : (op.effect s).writes = [⟨.reg d,v⟩]) :
    ∃ t, Path root t next ∧ gpr t = setReg (gpr s) d v ∧ (op.effect s).Holds s t := by
  obtain ⟨t,step,r,e,m⟩ := Ops.advance (i := op) pin h.mapped h.ready pre
  rw [put] at m
  refine ⟨t,h.next step r (e.rip.trans dst) m,written ?_ ?_,e⟩
  · have w := e.writes
    rw [put] at w
    exact w
  · intro k ne
    exact e.agrees.agree (.reg k) (by
      cases f : (op.effect s).flags <;> simp [Effect.components,put,f,ne]) rfl

def began (s : X86.State σ) := memLoad s.external (gpr s 5 + (-64#64)) 64
def flag (s : X86.State σ) := memLoad s.external (gpr s 5 + (-41#64)) 8
def budget (s : X86.State σ) := memLoad s.external (gpr s 5 + (-52#64)) 32

theorem elapsed (h : At s 0x4a95)
    (start : DataReadable s (gpr s 5 + (-64#64)) 8)
    (blocked : DataReadable s (gpr s 5 + (-41#64)) 1)
    {disabled : Bool} (binary : flag s = flagByte disabled) :
    ∃ t, Path s t (if (began s).toNat ≤ (gpr s 0).toNat ∧ flag s = 0 then
        0x4aa8 else 0x4bf6) ∧
      gpr t 0 = gpr s 0 - began s ∧ Keep s t [0,1] := by
  obtain ⟨a,pa,ga,f⟩ := editFlags h.start (op := op4a95 h.wide) 0x4a99 0
    (gpr s 0 - began s) (pinned4a95 h.wide) ⟨h.ip,start⟩ rfl rfl
  have cf : cond a 2 = decide ((gpr s 0).toNat < (began s).toNat) := by
    rw [CoreTransfer.cond,condHolds_2]
    exact f.flags.1
  obtain ⟨b,pb,gb⟩ := pa.edit (op := op4a99 h.wide) 0x4a9c 1
    (mergeGPR 8 (flagByte (cond a 2)) (gpr a 1)) (pinned4a99 h.wide) pa.ip rfl rfl
  have bp : gpr b 5 = gpr s 5 := by rw [gb,ga]; rfl
  have same : flag b = flag s := by rw [flag,flag,bp,pb.mem]
  have r : DataReadable b (gpr b 5 + (-41#64)) 1 := by
    rw [bp]; exact blocked.of_external_eq pb.mem
  obtain ⟨c,pc,gc,_⟩ := editFlags pb (op := op4a9c h.wide) 0x4a9f 1
    (mergeGPR 8 (low b 1 ||| flag b) (gpr b 1)) (pinned4a9c h.wide) ⟨pb.ip,r⟩ rfl rfl
  obtain ⟨d,pd,gd,z⟩ := pc.plain (op := op4a9f h.wide) 0x4aa2
    (pinned4a9f h.wide) pc.ip rfl rfl
  obtain ⟨t,pt,gt⟩ := pd.branch (op := op4aa2 h.wide) 0x4bf6 0x4aa8 4
    (pinned4aa2 h.wide) pd.ip rfl rfl
  have flags : CoreTransfer.status d = cmpSpec (low c 1) 1 := sameFlags z.flags
  have byte : low c 1 = low b 1 ||| flag b := by rw [low,gc]; exact setWidth_mergeGPR8 _ _
  have octet : low b 1 = flagByte (cond a 2) := by rw [low,gb]; exact setWidth_mergeGPR8 _ _
  rw [CoreTransfer.cond,condHolds_4,flags,cmpSpec_ZF,byte,octet,cf,same,binary] at pt
  refine ⟨t,?_,by rw [gt,gd,gc,gb,ga]; rfl,?_⟩
  · rw [binary]
    by_cases earlier : (gpr s 0).toNat < (began s).toNat
    · rw [ite_eq_right (fun q => Nat.not_le_of_lt earlier q.1)]
      rw [decide_eq_true earlier] at pt
      cases disabled <;> exact pt
    · rw [decide_eq_false earlier] at pt
      simp only [Nat.le_of_not_lt earlier,true_and]
      cases disabled <;> exact pt
  · intro i ok
    simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at ok
    rw [gt,gd,gc,gb,ga]
    simp only [setReg,ite_eq_right ok.1,ite_eq_right ok.2]

end JobChannel.HTTPS.Agent.ServiceElf.Code
