import Harness.Proofs.HighMainBootPageSpec
import Harness.Proofs.HighMainCallsSpec
import Harness.Proofs.HighMainFrameSpec
import Harness.Proofs.HighPageGuardSpec
import Harness.Proofs.ProcessTransportColdGuard

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxRecDepth 8192
set_option maxHeartbeats 1500000

namespace JobChannel.HTTPS.Agent.ServiceElf.Transport.HighMain
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open Launch.Machine (srcEnd dstAddr)
open scoped JobChannel.Broker.Linked.Binary.Slot3 JobChannel.Startup.Virtual

variable {r : KernelRun} {k : Nat} {s root u : Slot.CPU}

theorem localStack (cold : ColdMain r k s root)
    (entry : Code.MainEntry root u (pcAt 0x13)) : stackPtr u = 0x103feff60 := by
  have sp := entry.rsp.trans cold.sp
  have localSp := congrArg (fun x : Word => x-48-40) sp
  simp only [BitVec.add_sub_cancel] at localSp
  exact localSp.trans (by decide)

private theorem localBase (cold : ColdMain r k s root)
    (entry : Code.MainEntry root u (pcAt 0x13)) : Code.Base root u := by
  have sp := localStack cold entry
  refine ⟨?_,by rw [sp]; decide,entry.rsp,by rw [sp]; decide,entry.frame.2,entry.aligned⟩
  exact (Slot.Backed.lower (s := root) (x := stackPtr u) (n := 6) cold.live (by rw [sp]; decide)
    (by rw [sp]; decide)).move entry.delta

theorem bootPage (frame : Frame) (calls : Calls) (page : HighPage.Consume)
    (guard : HighPage.Guarded) : BootPage := by
  intro r k s root cold
  obtain ⟨u,entry,prologue,saves⟩ := frame.prologue cold.frame
  have base := localBase cold entry
  have input := cold.inputs.move entry.delta (by rw [localStack cold entry]; decide)
  obtain ⟨a,callWalk,callStores,inv,dst,src,keep⟩ :=
    calls.consumeCall (n := 2) (base.saved entry.here (by decide))
  have dist := inv.distance
  have high := base.high
  have finish {v : Slot.CPU}
      (run : Launch.Machine.Consumed a v (Slot.pageOf r k) (r.world.payload 3))
      (route : Code.LaunchRoute a v (Slot.pageOf r k) (r.world.payload 3)) :
      Code.Launched root u v (Slot.pageOf r k) (r.world.payload 3) := by
    have ret := run.rip.trans inv.frame.bank.top
    have sp := run.sp.trans inv.sp
    have bp : gpr v 5 = gpr u 5 := (run.kept _ (by decide)).trans (keep _ (by decide))
    have mapped := inv.frame.next run.delta.change (by decide)
    have delta := (inv.delta.expand (Nat.le_trans (by decide : dstAddr.toNat ≤ srcEnd) (by omega))
      (Nat.le_refl _)).then (run.delta.change.expand (Nat.le_refl _) (by omega))
    exact ⟨⟨a,inv,run,route⟩,base.move delta (by rw [←base.dist]; omega) sp bp,
      ⟨mapped,run.ready,entry.here.wide,ret⟩,sp,bp,run.answer⟩
  have inScope {x y : Slot.CPU} (steps : LocalPath Launch.Machine.consumeCode x y)
      (stores : PageStores x y) (endAt : y.RIP = pcAt 0x49b8 ∨ y.RIP = pcAt 0x198d) :
      BeforePage x y := by
    apply guard steps stores.walk endAt SiteScope.beforePage
    intro i ne
    change if i = 0x49b8 then False else True
    rw [ite_eq_right ne]
    trivial
  obtain ⟨issue,stores,path,out⟩ := page (file := r.world.payload 3) inv.frame ⟨src,dst⟩
    (input.move inv.delta (by omega)) (by omega)
  have pathTo (endAt : issue.RIP = pcAt 0x49b8 ∨ issue.RIP = pcAt 0x198d) :
      PageSegment root issue :=
    ⟨BeforePage.join prologue (BeforePage.join callWalk (inScope path stores endAt)),
      saves.join (callStores.join stores)⟩
  cases online : Page.network (Slot.pageOf r k) with
  | false =>
    rw [online] at out
    have run := finish out (.inl ⟨online,path⟩)
    refine .inl ⟨online,issue,pathTo (.inl run.here.ip),u,run,entry,?_⟩
    intro addr parsed
    simp [Page.parse,online] at parsed
  | true =>
    rw [online] at out
    obtain ⟨pending,resume⟩ := out
    refine .inr ⟨online,a,issue,pathTo (.inr pending.frame.rip),pending,?_⟩
    intro back reply
    obtain ⟨v,done,tail,route,mac⟩ := resume back reply
    have run := finish done (.inr ⟨online,issue,back,pending,reply,route⟩)
    exact ⟨v,⟨inScope route tail (.inl run.here.ip),tail⟩,u,run,entry,mac⟩

end JobChannel.HTTPS.Agent.ServiceElf.Transport.HighMain
