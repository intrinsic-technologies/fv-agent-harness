import Harness.Proofs.ProcessToolsMainReceive

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxRecDepth 16384
set_option maxHeartbeats 2400000

namespace JobChannel.HTTPS.Agent.ProcessTools.Main
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open Controller (word natWord)
open ToolsShared ToolsArgs Harness.Spec.Runtime
open ProcessResults (Descriptor)
open scoped JobChannel.Broker.Linked.Binary.Slot3 JobChannel.Startup.Virtual

variable {r : KernelRun} {k j l left : Nat} {s t : CPU} {x base : Word}
    {body : Bool} {pre : Bytes}

theorem offsetNat (x : Word) (i : Nat) (bound : x.toNat + i < 2^64) :
    (word i + x).toNat = x.toNat + i := by
  rw [BitVec.add_comm]
  exact ToolsShared.bump_nat x i bound

private theorem ReadBack.restore (h : ReadBack r k j l s t x left) (reg : Registers s)
    (desc : Descriptor s) (lo : 0x10000c0b8 ≤ x.toNat)
    (hi : x.toNat + min left 4096 ≤ 0x103feffb8) : Registers t ∧ Descriptor t := by
  have d := h.change
  refine ⟨⟨⟨d.live reg.loaded,(h.regs 4 (by decide)).trans reg.sp,
    (h.regs 5 (by decide)).trans reg.bp,reg.ret.keep d ?_,reg.argv.kept d ?_⟩,
    (h.regs 13 (by decide)).trans reg.cap,(h.regs 12 (by decide)).trans reg.base⟩,
    desc.move d ?_⟩ <;> unfold SpanAt <;> intros <;> omega

private theorem ReadBack.append (h : ReadBack r k j l s t (word pre.length + base) left)
    (old : Resident s.external base pre) (bound : base.toNat + pre.length < 2^64)
    {xs : Bytes} (new : Resident t.external (word pre.length + base) xs) :
    Resident t.external base (pre ++ xs) := by
  have eq := offsetNat base pre.length bound
  apply Resident.append (h.change.bytes old (Nat.le_of_lt bound) (by unfold SpanAt; intros; omega))
  rw [BitVec.add_comm] at new
  exact new

private theorem ReadBack.site (h : ReadBack r k j l s t x left)
    (start : Binary.Site (readCode body) s (readPC body 0xa8 0x139))
    (reg : Registers t) : Binary.Site (readCode body) t (readPC body 0xaa 0x13b) := by
  refine ⟨h.active.ready,?_,wide,reg.loaded.code (c := readCode body) ?_⟩
  · rw [h.ip,start.rip]
    cases body <;> rfl
  · cases body
    · exact ToolsElf.preludeFound
    · exact ToolsElf.inputFound

private theorem stopped (site : Binary.Site (readCode body) t (readPC body 0xaa 0x13b))
    (bad : (gpr t 0).toInt ≤ 0) (flag : gpr t 14 = 1) (reg : Registers t) :
    ∃ u, Path OffGate t u ∧ ExitTrap u := by
  cases body
  · exact headerStop site bad flag reg.loaded reg.sp reg.ret
  · exact payloadStop site bad flag reg.loaded reg.sp reg.ret

theorem ReadBack.progress (h : ReadBack r k j l s t (word pre.length + base) left)
    (start : Binary.Site (readCode body) s (readPC body 0xa8 0x139))
    (req : ToolsElf.Issued s 0 (word pre.length + base) left)
    (reg : Registers s) (desc : Descriptor s) (flag : gpr s 14 = 1)
    (count : gpr s 8 = word pre.length) (old : Resident s.external base pre)
    (lo : 0x10000c0b8 ≤ base.toNat) (hi : base.toNat + pre.length + left ≤ 0x103feffb8)
    (small : pre.length + left < 2^32) :
    (Pipes.taken r k (l-k) .command = Pipes.taken r k (j-k) .command ∧
      ∃ u, Path OffGate t u ∧ ExitTrap u) ∨
    ∃ xs : Bytes, 0 < xs.length ∧ xs.length ≤ left ∧
      Pipes.taken r k (l-k) .command = Pipes.taken r k (j-k) .command ++ xs ∧
      ∃ u, Path OffGate t u ∧ u.external = t.external ∧
        Binary.Site (readCode body) u (readPC body 0x77 0x117) ∧ Registers u ∧ Descriptor u ∧
        gpr u 8 = word (pre ++ xs).length ∧ gpr u 15 = gpr s 15 ∧
        Resident u.external base (pre ++ xs) := by
  have eq := offsetNat base pre.length (by omega)
  obtain ⟨rt,dt⟩ := h.restore reg desc (by omega) (by omega)
  have site := h.site (body := body) start rt
  rcases h.outcome with ⟨bad,same⟩ | ⟨xs,pos,bound,ret,new,taken⟩
  · exact .inl ⟨same,stopped (body := body) site bad ((h.regs 14 (by decide)).trans flag) rt⟩
  obtain ⟨u,p,advanced,keep⟩ := advanceRead (body := body) site
    ((h.regs 8 (by decide)).trans count) ret ((h.regs 2 (by decide)).trans req.length)
    pos bound (Nat.min_le_right _ _) (by omega)
  have ru := rt.same p.mem (keep 4 (by decide)) (keep 5 (by decide))
    (keep 13 (by decide)) (keep 12 (by decide))
  refine .inr ⟨xs,pos,by omega,taken,u,
    .early (.ofLocal p.route (by cases body <;> decide)),p.mem,p.toSite,ru,
    descriptorSame dt p.mem,?_,(keep 15 (by decide)).trans (h.regs 15 (by decide)),?_⟩
  · rw [List.length_append,advanced]
  · rw [p.mem]
    exact h.append old (by omega) new

end JobChannel.HTTPS.Agent.ProcessTools.Main
