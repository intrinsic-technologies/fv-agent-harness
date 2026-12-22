import Harness.Proofs.ProcessWorkRunWriteCode
import Harness.Proofs.ProcessWorkRunWriteEnter
import Harness.Proofs.ProcessWorkRunChildCalls

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxRecDepth 16384
set_option maxHeartbeats 2200000

namespace Harness.Proofs.ProcessWorkRun.Child
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open JobChannel.HTTPS.Agent JobChannel.HTTPS.Agent.ProcessTools
open Harness.Spec.Runtime ToolsShared
open ToolsElf (fullCode fullFound)
open ToolsEffects (body209a body209aFound)
open Kernel.Spec Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Direct
open ProcessView (Next Call link)
open ProcessResults (Route)
open ChildCreate (Binding)
open scoped JobChannel.Broker.Linked.Binary.Slot3 JobChannel.Startup.Virtual

theorem Visit.finished {r : KernelRun} {b h j k n : Nat} {q : Fin 16} {s t : CPU}
    (v : Visit r q b h j s) (w : Trace r q k n b h)
    (path : ProcessResults.Route s t) (ready : ReadyToStep t) (ip : t.RIP = pcAt 0x21b7)
    (image : Loaded t.external) : NonFile r q h := by
  have site : Binary.Site body209a t 0x21b7 :=
    ⟨ready,ip,ToolsShared.wide,image.code body209aFound⟩
  obtain ⟨u,p,num,_⟩ := Wire.exit127 site
  obtain ⟨l,_,last,issued⟩ :=
    v.issue w (path.append p.route) (by rw [p.mem]; exact image) p.rip
  have same := last.exit w issued num
  subst l
  have number := last.active.rax.trans num
  refine ⟨nonPoll _ (by rw [number]; decide),ordinary (by rw [number]; decide) ?_ ?_⟩
  · intro mem
    rw [number] at mem
    exact False.elim ((by decide : (25 : BitVec 64) ∉ ([1,5,28] : List (BitVec 64))) mem)
  · intro eq
    exact False.elim ((by decide : (25 : BitVec 64) ≠ 28) (number.symm.trans eq))

variable {r : KernelRun} {q row : Fin 16} {b h j k n : Nat} {s t : CPU}

private theorem writeResume (v : Visit r q b h j s) (w : Trace r q k n b h)
    (issued : Issued r q j s) (num : gpr s 0 = 1) (ip : s.RIP = pcAt 0x1072)
    (nonzero : q ≠ 0) (earlier : j < h) :
    ∃ l t, Next r.state q j l ∧ Visit r q b h l t ∧ t.RIP = pcAt 0x1074 ∧
      t.external = s.external ∧ stackPtr t = stackPtr s ∧ gpr t 3 = gpr s 3 ∧
      gpr t 0 ≠ 0xfffffffffffffff5 := by
  obtain ⟨l,le,next⟩ := w.next v earlier
  have hi := Nat.le_trans le (Nat.le_of_lt w.high)
  have actual := v.active.rax.trans num
  have stable : ProcessView.nr r.state j ∈ ProcessTools.ordinaryCalls := by rw [ProcessView.nr,actual]; decide
  have noneOut : ∀ a, ¬ ProcessView.output (r.state j) q a := by
    intro a
    rw [ProcessView.output,actual]
    exact id
  obtain ⟨ret,active⟩ := issued.resume w.kernel w.cov w.pv (Nat.le_trans w.low v.lo)
    hi next stable noneOut v.active.toSample
  have pc := (issued.returned ret.regs).1
  rw [ip] at pc
  have boot : Booted pin r.world r.env r.initial := by rw [pin_eq_pinned]; exact r.boot
  have call : Call pin r.state q j := by rw [pin_eq_pinned]; exact issued.call
  refine ⟨l,_,next,v.later next le active,pc,rfl,?_,?_,writeCode boot (w.cov.mono hi)
    call actual nonzero next⟩
  · change (r.state l).cpu.GPR[4] = gpr s 4
    rw [ret.regs.gpr 4 (by decide) (by decide)]
    exact (v.active.equal.regs.gpr 4).symm
  · change (r.state l).cpu.GPR[3] = gpr s 3
    rw [ret.regs.gpr 3 (by decide) (by decide)]
    exact (v.active.equal.regs.gpr 3).symm

theorem Visit.writes (v : Visit r q b h j s) (w : Trace r q k n b h)
    (nonzero : q ≠ 0)
    (live : ∀ u, b ≤ u → u ≤ h → Transport.live link (r.state u) q)
    (writer : Binding (r.state j) q 1 row true)
    (path : Route s t) (offer : Offer t) : NonFile r q h := by
  have cov := w.cov.mono (Nat.le_of_lt w.high)
  suffices go : ∀ d a x y, h-a = d → Visit r q b h a x →
      Binding (r.state a) q 1 row true → Route x y → Offer y → NonFile r q h from
    go _ _ _ _ rfl v writer path offer
  intro d
  induction d using Nat.strongRecOn with
  | ind d ih =>
    intro a x y dist visit prior route start
    obtain ⟨z,p,num,fd,_,_,keep⟩ := ToolsEffects.offerRemaining_kept start.site
    have stack := start.toWriteStack.keep p.mem (keep 4 (by decide))
    obtain ⟨m,gap,atWrite,issued⟩ := visit.issue w (route.append p.route) stack.live p.rip
    have slots := gap.slots BlockFrame.atUser (cov.mono atWrite.hi)
      visit.active.user atWrite.active.user
      (fun u lo hi => live u (Nat.le_trans visit.lo lo) (Nat.le_trans hi atWrite.hi))
    have pipe := (slots.binding 1 row true).mpr prior
    have number := atWrite.active.rax.trans num
    rcases Nat.eq_or_lt_of_le atWrite.hi with eq | earlier
    · subst m
      refine ⟨nonPoll _ (by rw [number]; decide),ordinary (by rw [number]; decide) ?_ ?_⟩
      · intro _
        have target : (r.state h).cpu.GPR[7] = 1 :=
          (atWrite.active.equal.regs.gpr 7).symm.trans (fd.trans start.writer)
        rw [target]
        exact toPipeFd pipe
      · intro bad
        exact False.elim ((by decide : (1 : BitVec 64) ≠ 28) (number.symm.trans bad))
    obtain ⟨l,u,next,later,ip,mem,sp,out,code⟩ :=
      writeResume atWrite w issued num p.rip nonzero earlier
    have image := stack.keep mem sp
    have site : Binary.Site fullCode u 0x1074 :=
      ⟨later.active.ready,ip,ToolsShared.wide,image.live.code fullFound⟩
    have fd3 := out.trans ((keep 3 (by decide)).trans start.writer)
    obtain ⟨t',after,again | ⟨ready,exit,loaded⟩⟩ := image.branch site fd3 code
    · have more := stableSlots BlockFrame.atUser (cov.mono later.hi) (Nat.le_of_lt next.order)
        atWrite.active.user.1 later.active.user
        (fun u lo hi => live u (Nat.le_trans atWrite.lo lo) (Nat.le_trans hi later.hi)) (by
          intro t mt tl call
          rcases Nat.eq_or_lt_of_le mt with eq | lt
          · subst t
            rw [ProcessView.nr,number]
            decide
          exact (next.away t lt tl ⟨call.1,call.2.1⟩).elim)
      have am := gap.le
      have ml := next.order
      have lh := later.hi
      exact ih (h-l) (by omega) l _ _ rfl later ((more.binding 1 row true).mpr pipe) after again
    exact later.finished w after ready exit loaded

end Harness.Proofs.ProcessWorkRun.Child
