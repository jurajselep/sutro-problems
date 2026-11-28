#include <algorithm>
#include <functional>
#include <queue>
#include <vector>

struct Edge {
    int to, reverse, capacity, cost;
};

extern "C" int prefix_bound(int n, int count, const int* intervals) {
    // Vertex n+1 is just past the final (exit-read) cut n.
    int sink = n + 1;
    std::vector<std::vector<Edge>> graph(sink + 1);
    auto add_edge = [&](int from, int to, int capacity, int cost) {
        int forward = graph[from].size(), reverse = graph[to].size();
        graph[from].push_back({to, reverse, capacity, cost});
        graph[to].push_back({from, forward, 0, -cost});
    };
    for (int cut = 0; cut < sink; ++cut)
        add_edge(cut, cut+1, count, 0);
    int total = 0;
    std::vector<int> widths(sink + 1);
    for (int v = 0; v < count; ++v) {
        int a = intervals[3*v], b = intervals[3*v+1], reads = intervals[3*v+2];
        add_edge(a, b+1, 1, -reads);
        total += reads;
        ++widths[a];
        --widths[b+1];
    }
    int width = 0, live = 0;
    for (int delta : widths) {
        live += delta;
        width = std::max(width, live);
    }

    // The initial graph of usable arcs is acyclic. Its distances are feasible
    // reduced-cost potentials for all subsequent residual Dijkstra passes.
    constexpr int inf = 100000000;
    std::vector<int> potential(sink+1, inf);
    potential[0] = 0;
    for (int from = 0; from < sink; ++from)
        for (const Edge& edge : graph[from])
            if (edge.capacity)
                potential[edge.to] = std::min(potential[edge.to], potential[from] + edge.cost);

    int lower = total, packed = 0;
    for (int capacity = 1; capacity < width; ++capacity) {
        std::vector<int> dist(sink+1, inf), parent(sink+1), via(sink+1);
        using Pair = std::pair<int, int>;
        std::priority_queue<Pair, std::vector<Pair>, std::greater<Pair>> queue;
        queue.push({0, 0});
        dist[0] = 0;
        while (!queue.empty()) {
            auto [distance, from] = queue.top();
            queue.pop();
            if (distance != dist[from]) continue;
            for (int i = 0; i < int(graph[from].size()); ++i) {
                const Edge& edge = graph[from][i];
                if (!edge.capacity) continue;
                int next = distance + edge.cost + potential[from] - potential[edge.to];
                if (next >= dist[edge.to]) continue;
                dist[edge.to] = next;
                parent[edge.to] = from;
                via[edge.to] = i;
                queue.push({next, edge.to});
            }
        }
        for (int v = 0; v <= sink; ++v) potential[v] += dist[v];
        packed -= potential[sink];
        for (int dest = sink; dest != 0;) {
            int from = parent[dest];
            Edge& edge = graph[from][via[dest]];
            --edge.capacity;
            ++graph[dest][edge.reverse].capacity;
            dest = from;
        }
        for (int tier = 1; tier*tier <= capacity; ++tier)
            if (tier*tier == capacity) lower += total - packed;
    }
    return lower;
}
