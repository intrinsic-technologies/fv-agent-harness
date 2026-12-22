import Harness.Proofs.ProcessToolsCopy
import Harness.Proofs.ProcessToolsCheckName

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxRecDepth 16384
set_option maxHeartbeats 2000000

namespace JobChannel.HTTPS.Agent.ProcessTools.Installer
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open JobChannel.Controller (word)
open ToolsShared ToolsArgs ToolsEffects
open scoped JobChannel.Broker.Linked.Binary.Slot3 JobChannel.Startup.Virtual

variable {s t a u : CPU} {i : Nat} {e : Entry}

def LocalsArea (j : Nat) : Prop := 0x103feff38 ≤ j ∧ j < 0x103feff48

structure Prepared (s t : CPU) (e : Entry) : Prop where
  site : Binary.Site installer t 0x17e8
  path : ParserRoute s t
  diff : Changed s.external t.external LocalsArea
  locals : Locals t.external e (dword s 12)
  arg : gpr t 7 = 0x10002c0d0
  ptr : gpr t 6 = pcAt e.addr
  len : gpr t 2 = gpr s 13 + 1
  scratch : gpr t 12 = 0x10002c0d0
  same : ∀ r ∈ ([3,4,5,13,14,15] : List Reg), gpr t r = gpr s r

private theorem saveFlag (site : Binary.Site installer s 0x17cf)
    (mem : Loaded s.external) (bp : gpr s 5 = 0x103feff70) :
    ∃ t, Binary.Site installer t 0x17d3 ∧ ParserRoute s t ∧ gpr t = gpr s ∧
      Changed s.external t.external LocalsArea ∧ memLoad t.external 0x103feff44 32 = dword s 12 := by
  have pos : gpr s 5 + (-0x2c#64) = 0x103feff44 := by rw [bp]; rfl
  obtain ⟨t,p⟩ := store17cf_traced site (mem.write (by rw [pos]; unfold Area; decide))
  rw [pos] at p
  have diff : Changed s.external t.external LocalsArea := by
    rw [p.mem]
    exact (change _ _ _ (by decide)).widen (by
      have : (0x103feff44 : Word).toNat = 0x103feff44 := rfl
      unfold SpanAt LocalsArea
      intros
      omega)
  refine ⟨t,⟨p.ready,p.rip,site.wide,(diff.live mem).code installerFound⟩,
    .one site.rip p.trace,p.regs,diff,?_⟩
  rw [p.mem]
  exact mem.self _ _ (by unfold Area; decide) (by decide) (by decide)

private theorem savePath {success : BitVec 32} (site : Binary.Site installer s 0x17e1)
    (mem : Loaded s.external) (bp : gpr s 5 = 0x103feff70)
    (flag : memLoad s.external 0x103feff44 32 = success) (ptr : gpr s 15 = pcAt e.addr) :
    ∃ t, Binary.Site installer t 0x17e5 ∧ ParserRoute s t ∧ gpr t = gpr s ∧
      Changed s.external t.external LocalsArea ∧ Locals t.external e success := by
  have pos : gpr s 5 + (-0x38#64) = 0x103feff38 := by rw [bp]; rfl
  obtain ⟨t,p⟩ := store17e1_traced site (mem.write (by rw [pos]; unfold Area; decide))
  rw [pos,ptr] at p
  have diff : Changed s.external t.external (SpanAt 0x103feff38 8) := by
    rw [p.mem]
    exact change _ _ _ (by decide)
  have start : (0x103feff38 : Word).toNat = 0x103feff38 := rfl
  have last : (0x103feff44 : Word).toNat = 0x103feff44 := rfl
  refine ⟨t,⟨p.ready,p.rip,site.wide,(diff.live mem).code installerFound⟩,
    .one site.rip p.trace,p.regs,diff.widen (by unfold SpanAt LocalsArea; intros; omega),?_,?_⟩
  · rw [diff.load _ _ (by decide) (by unfold SpanAt; intros; omega),flag]
  · rw [p.mem]
    exact mem.self _ _ (by unfold Area; decide) (by decide) (by decide)

theorem prepare (site : Binary.Site installer s 0x17cf)
    (mem : Loaded s.external) (bp : gpr s 5 = 0x103feff70) (ptr : gpr s 15 = pcAt e.addr) :
    ∃ t, Prepared s t e := by
  obtain ⟨a,ha,pa,ga,da,flag⟩ := saveFlag site mem bp
  obtain ⟨b,pb,gb⟩ := at17d3 ha.tracked
  obtain ⟨c,pc,gc⟩ := at17d7 pb
  obtain ⟨d,pd,gd⟩ := at17de pc
  have bpd : gpr d 5 = 0x103feff70 := by rw [gd,gc,gb,ga]; exact bp
  have ptrd : gpr d 15 = pcAt e.addr := by rw [gd,gc,gb,ga]; exact ptr
  obtain ⟨f,hf,pf,gf,df,locals⟩ := savePath (success := dword s 12) pd.toSite (by rw [pd.mem]; exact da.live mem)
    bpd (by rw [pd.mem]; exact flag) ptrd
  obtain ⟨t,pt,gt⟩ := at17e5 hf.tracked
  refine ⟨t,pt.toSite,((pa.join (.ofLocal pd.route)).join pf).join (.ofLocal pt.route),?_,?_,
    ?_,?_,?_,?_,?_⟩
  · rw [pt.mem]
    rw [pd.mem] at df
    exact da.trans df
  · rw [pt.mem]; exact locals
  · rw [gt,gf,gd,gc,gb,ga]; rfl
  · rw [gt,gf]; exact ptrd
  · rw [gt,gf,gd,gc,gb,ga]; rfl
  · rw [gt,gf,gd,gc,gb,ga]; rfl
  · intro r hr
    rw [gt,gf,gd,gc,gb,ga]
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hr
    rcases hr with rfl|rfl|rfl|rfl|rfl|rfl <;> rfl

end JobChannel.HTTPS.Agent.ProcessTools.Installer
