import AgarDensity.Tables4x4x2

namespace AgarDensity

def bs44_0 : ByteArray := buildReachChunk 0

theorem reach_chunk_0 : checkReachChunk 0 bs44_0 = true := by
  native_decide

theorem score_chunk_0 : checkScoreChunk 0 bs44_0 = true := by
  native_decide

end AgarDensity
