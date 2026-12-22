import Harness.Proofs.ProcessResultsClose

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxRecDepth 16384
set_option maxHeartbeats 5000000

namespace JobChannel.HTTPS.Agent.ProcessResults
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open scoped JobChannel.Broker.Linked.Binary.Slot3 JobChannel.Startup.Virtual
open ToolsShared
variable {s t u origin : CPU}
open ToolsEffects (body1e7f body1e7fFound body2000 body2000Found)

private structure Popping (s t : CPU) (pc offset : Nat) : Prop where
  path : ToolsTrace.LocalPath body2000 s t
  site : Binary.Site body2000 t pc
  mem : t.external = s.external
  status : gpr t 0 = (dword s 15).setWidth 64
  sp : stackPtr t = stackPtr s + BitVec.ofNat 64 offset

def StackRoom (s : CPU) := 0x103ef0000 ≤ (stackPtr s).toNat ∧
  (stackPtr s).toNat + 0xd0 ≤ 0x103ff0000

private theorem pop {pc off : Nat} {bs : Bytes} (h : Popping s t pc off) (d : Reg)
    (next len : Nat) (ne : d ≠ 0) (bound : off ≤ 0xc0)
    (step : StepEffect (DataPopPre (pcAt pc)) (codeRange (pcAt pc) bs)
      (popR64Effect (σ := Mem) (pcAt pc) len d))
    (exactly : StepExact (DataPopPre (pcAt pc)) (codeRange (pcAt pc) bs)
      (popR64Effect (σ := Mem) (pcAt pc) len d))
    (base : pcAt body2000.base + BitVec.ofNat 64 (pc-body2000.base) = pcAt pc)
    (bytes : (body2000.bytes.drop (pc-body2000.base)).take bs.length = bs)
    (dest : pcAt pc + BitVec.ofNat 64 len = pcAt next)
    (image : Loaded s.external) (room : StackRoom s)
    (raw : ToolsTrace.EncodingAt pc bs := by unfold ToolsTrace.EncodingAt; kernel_rfl)
    (flow : ToolsTrace.Flows pc next := by unfold ToolsTrace.Flows ToolsTrace.Enough; kernel_rfl)
    (access : ToolsTrace.operandAt pc = .take := by kernel_rfl)
    (range : (pcAt body2000.base).toNat ≤ (pcAt pc).toNat ∧
      (pcAt pc).toNat < (pcAt body2000.base).toNat + body2000.bytes.length := by decide) :
    ∃ u, Popping s u next (off+8) ∧
      gpr u d = memLoad s.external (stackPtr s + BitVec.ofNat 64 off) 64 ∧ Keep t u [4,d] := by
  have mem : Loaded t.external := h.mem.symm ▸ image
  have ok : Area (stackPtr t) 8 := by
    unfold StackRoom at room
    rw [h.sp]
    refine Or.inr ?_
    rw [BitVec.toNat_add_of_lt] <;> simp only [BitVec.toNat_ofNat] <;> omega
  obtain ⟨u,ready,ip,done⟩ := ToolsTrace.popReg h.site (mem.read ok) next d len step exactly base bytes dest raw flow access
  have live : Loaded u.external := done.mem.symm ▸ mem
  have inside : Member body2000 t := by rw [Member,h.site.rip]; exact range
  refine ⟨u,⟨h.path.join (.cons inside done.trace (.nil _)),⟨ready,ip,wide,live.code body2000Found⟩,done.mem.trans h.mem,
    (done.keep 0 (by simp; exact Ne.symm ne)).trans h.status,?_⟩,?_,done.keep⟩
  · rw [done.rsp,h.sp,BitVec.ofNat_add,BitVec.add_assoc]
  · rw [done.set]
    change memLoad t.external (stackPtr t) 64 = _
    rw [h.mem,h.sp]

structure InvokeStack (s : CPU) : Prop where
  image : Loaded s.external
  site : Binary.Site body2000 s 0x2085
  space : StackRoom s
  saved : memLoad s.external (stackPtr s + 0xc8) 64 = pcAt 0x1be

structure Invoked (s t : CPU) : Prop where
  trace : ToolsTrace.LocalPath body2000 s t
  site : Binary.Site ToolsElf.outputCode t 0x1be
  mem : t.external = s.external
  result : gpr t 0 = (dword s 15).setWidth 64
  sp : stackPtr t = stackPtr s + 0xd0
  bp : gpr t 5 = memLoad s.external (stackPtr s + 0xc0) 64
  r15 : gpr t 15 = memLoad s.external (stackPtr s + 0xb8) 64
  r14 : gpr t 14 = memLoad s.external (stackPtr s + 0xb0) 64
  r13 : gpr t 13 = memLoad s.external (stackPtr s + 0xa8) 64
  r12 : gpr t 12 = memLoad s.external (stackPtr s + 0xa0) 64
  rbx : gpr t 3 = memLoad s.external (stackPtr s + 0x98) 64

theorem InvokeStack.finish (h : InvokeStack s) : ∃ t, Invoked s t := by
  obtain ⟨s0,path,result,sp⟩ := invokeStatus h.site
  have p0 : Popping s s0 0x208f 0x98 := ⟨path.route,path.toSite,path.mem,result,sp⟩
  obtain ⟨s1,p1,rbx,_⟩ := pop p0 3 0x2090 1 (by decide) (by decide)
    (pop_r64_effect_step_data 0x10000208f 0x5b (by decide) (by decide))
    (pop_r64_effect_exact_data 0x10000208f 0x5b (by decide)) rfl rfl rfl h.image h.space
  obtain ⟨s2,p2,r12,k2⟩ := pop p1 12 0x2092 2 (by decide) (by decide)
    (pop_r64_rex_effect_step_data 0x100002090 0x41 0x5c (by decide) (by decide) (by decide))
    (pop_r64_rex_effect_exact_data 0x100002090 0x41 0x5c (by decide) (by decide)) rfl rfl rfl h.image h.space
  obtain ⟨s3,p3,cap,k3⟩ := pop p2 13 0x2094 2 (by decide) (by decide)
    (pop_r64_rex_effect_step_data 0x100002092 0x41 0x5d (by decide) (by decide) (by decide))
    (pop_r64_rex_effect_exact_data 0x100002092 0x41 0x5d (by decide) (by decide)) rfl rfl rfl h.image h.space
  obtain ⟨s4,p4,r14,k4⟩ := pop p3 14 0x2096 2 (by decide) (by decide)
    (pop_r64_rex_effect_step_data 0x100002094 0x41 0x5e (by decide) (by decide) (by decide))
    (pop_r64_rex_effect_exact_data 0x100002094 0x41 0x5e (by decide) (by decide)) rfl rfl rfl h.image h.space
  obtain ⟨s5,p5,r15,k5⟩ := pop p4 15 0x2098 2 (by decide) (by decide)
    (pop_r64_rex_effect_step_data 0x100002096 0x41 0x5f (by decide) (by decide) (by decide))
    (pop_r64_rex_effect_exact_data 0x100002096 0x41 0x5f (by decide) (by decide)) rfl rfl rfl h.image h.space
  obtain ⟨s6,p6,bp,k6⟩ := pop p5 5 0x2099 1 (by decide) (by decide)
    (pop_r64_effect_step_data 0x100002098 0x5d (by decide) (by decide))
    (pop_r64_effect_exact_data 0x100002098 0x5d (by decide)) rfl rfl rfl h.image h.space
  have top : stackTop s6 = pcAt 0x1be := by
    change memLoad s6.external (stackPtr s6) 64 = _
    rw [p6.mem,p6.sp]; exact h.saved
  have live : Loaded s6.external := p6.mem.symm ▸ h.image
  have cell : DataReadable s6 (stackPtr s6) 8 := by
    have space := h.space
    unfold StackRoom at space
    apply live.read
    rw [p6.sp]
    refine Or.inr ?_
    change 0x103ef0000 ≤ (stackPtr s + 0xc8).toNat ∧ (stackPtr s + 0xc8).toNat + 8 ≤ 0x103ff0000
    rw [BitVec.toNat_add_of_lt] <;> have : (0xc8 : Word).toNat = 200 := rfl <;> omega

  obtain ⟨t,go⟩ := ToolsTrace.ret p6.site cell (by rw [top]; decide) rfl rfl
  have loaded : Loaded t.external := go.mem.symm ▸ live
  have ip := go.rip.trans top
  have inside : Member body2000 s6 := by rw [Member,p6.site.rip]; decide
  have last := go.trace (by rw [ip]; kernel_rfl)
  refine ⟨t,p6.path.join (.cons inside last (.nil _)),⟨go.ready,ip,wide,loaded.code ToolsElf.outputFound⟩,
    go.mem.trans p6.mem,(go.keep 0 (by decide)).trans p6.status,?_,
    (go.keep 5 (by decide)).trans bp,?_,?_,?_,?_,?_⟩
  · rw [go.rsp,p6.sp,BitVec.add_assoc]; rfl
  · rw [go.keep 15 (by decide), k6 15 (by decide)]
    exact r15
  · rw [go.keep 14 (by decide), k6 14 (by decide), k5 14 (by decide)]
    exact r14
  · rw [go.keep 13 (by decide), k6 13 (by decide), k5 13 (by decide), k4 13 (by decide)]
    exact cap
  · rw [go.keep 12 (by decide), k6 12 (by decide), k5 12 (by decide), k4 12 (by decide), k3 12 (by decide)]
    exact r12
  · rw [go.keep 3 (by decide), k6 3 (by decide), k5 3 (by decide), k4 3 (by decide), k3 3 (by decide), k2 3 (by decide)]
    exact rbx

end JobChannel.HTTPS.Agent.ProcessResults
